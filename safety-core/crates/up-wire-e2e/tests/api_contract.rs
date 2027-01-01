// SPDX-License-Identifier: Apache-2.0
#![cfg(test)]

//! What callers may rely on: traits, sizes, custody, redaction, exact
//! signatures and refusals. Every public type is listed here by hand; add a
//! new one in the same change that exports it.
//!
//! Most checks are compile errors, so `cargo test --no-run` finds them. The
//! code that must *not* compile is in the `compile_fail` doctests: forging a
//! `VerifiedPayload`, letting a `VerifiedPayload` outlive its frame, swapping
//! `protect_origin` arguments, passing a counter as a start time, and cloning
//! or moving twice a `ReplayWindow` or `DataIdTupleBytes`.

use core::error::Error;
use core::fmt::{Debug, Display};
use core::hash::Hash;
use core::mem::size_of;
use up_core::{RefusalCode, UCode, UStatusCode, WireEnvelope};
use up_wire_e2e::{
    AdmitError, AdmittedFrame, CanonicalEndpoint, CoveredFrame, CoveredSpan, Crc64Block, Crc64Xz,
    DataId, DataIdError, DataIdTuple, DataIdTupleBytes, E2eEnvelope, E2eError, E2eProfile1,
    EchoError, EncodedEndpoint, EndpointError, EnvelopeMode, FrameKind, Incarnation, OriginKind,
    ProtectedHeader, RefusalKind, ReplayDelivery, ReplayRefusal, ReplayRoute, ReplayWindow,
    ReplyDescriptor, ReplyExpectation, ReplyOutcome, ResponseFields, RouteResources,
    SequenceCounter, SequenceStamp, SlotExpectation, StartMillis, VerifiedPayload, VerifiedSpans,
};

/// Fails to compile unless each type meets every listed bound.
macro_rules! assert_impl {
    ($($ty:ty),+ $(,)? => $($bound:tt)+) => {
        const _: () = {
            const fn check<T: $($bound)+>() {}
            $(check::<$ty>();)+
        };
    };
}

/// Fails to compile (E0283 or E0790) if the type implements the trait: two
/// blanket impls then apply and `_` is ambiguous.
macro_rules! assert_not_impl {
    ($ty:ty: $bound:path) => {
        const _: () = {
            trait Ambiguous<Tag> {
                fn check() {}
            }
            struct Implemented;
            impl<T: ?Sized> Ambiguous<()> for T {}
            impl<T: ?Sized + $bound> Ambiguous<Implemented> for T {}
            let _ = <$ty as Ambiguous<_>>::check;
        };
    };
}

/// Fails to compile unless each type is `Copy` and no larger than the budget.
macro_rules! assert_small_copy {
    ($($ty:ty),+ $(,)? => $max_bytes:expr) => {
        const _: () = {
            const fn check<T: Copy>() {
                assert!(size_of::<T>() <= $max_bytes);
            }
            $(check::<$ty>();)+
        };
    };
}

// Every public type.
assert_impl!(
    AdmitError, AdmittedFrame<'static>, CanonicalEndpoint<'static>, CoveredFrame<'static>,
    CoveredSpan, Crc64Block<'static>, Crc64Xz, DataId, DataIdError, DataIdTuple<'static>,
    DataIdTupleBytes, E2eEnvelope<'static>, E2eError, E2eProfile1, EchoError,
    EncodedEndpoint<'static>, EndpointError, EnvelopeMode, FrameKind, Incarnation, OriginKind,
    ProtectedHeader, RefusalKind, ReplayDelivery, ReplayRefusal, ReplayRoute, ReplayWindow,
    ReplyDescriptor, ReplyExpectation, ReplyOutcome, ResponseFields, RouteResources,
    SequenceCounter, SequenceStamp, SlotExpectation<'static>, StartMillis,
    VerifiedPayload<'static>, VerifiedSpans<'static, 'static>
    => Send + Sync + Debug + PartialEq + Eq + Hash
);
assert_impl!(E2eEnvelope<'static> => WireEnvelope);
assert_impl!(DataId, SequenceCounter, StartMillis, Incarnation => Ord);
assert_impl!(
    AdmitError, DataIdError, E2eError, EchoError, EndpointError, ReplayRefusal
    => Display + Error + Send + Sync + 'static
);
assert_impl!(
    DataId, FrameKind, Incarnation, OriginKind, RefusalKind, ReplayRoute, ReplyOutcome,
    SequenceCounter, SequenceStamp, StartMillis
    => Display
);

assert_small_copy!(
    AdmitError, AdmittedFrame<'static>, CanonicalEndpoint<'static>, CoveredFrame<'static>,
    CoveredSpan, Crc64Block<'static>, Crc64Xz, DataId, DataIdError, DataIdTuple<'static>, E2eError,
    E2eProfile1, EchoError, EncodedEndpoint<'static>, EndpointError, EnvelopeMode, FrameKind,
    Incarnation, OriginKind, ProtectedHeader, RefusalKind, ReplayDelivery, ReplayRefusal,
    ReplayRoute, ReplyDescriptor, ReplyExpectation, ReplyOutcome, ResponseFields, RouteResources,
    SequenceCounter, SequenceStamp, SlotExpectation<'static>, StartMillis,
    VerifiedPayload<'static>, VerifiedSpans<'static, 'static>
    => 64
);
assert_small_copy!(E2eEnvelope<'static> => 80);

// The replay window is receiver state: one owner, never duplicated.
assert_not_impl!(ReplayWindow: Copy);
assert_not_impl!(ReplayWindow: Clone);
// 292 octets, never duplicated by an assignment.
assert_not_impl!(DataIdTupleBytes: Copy);
assert_not_impl!(DataIdTupleBytes: Clone);

// Exact signatures. Views borrow the frame, not the ID list or the window.
#[test]
fn public_signatures() -> TestResult {
    type VerifySerializedFn =
        for<'a> fn(FrameKind, DataId, &[DataId], &'a [u8]) -> Result<VerifiedPayload<'a>, E2eError>;
    type VerifySpansFn = for<'a, 's> fn(
        FrameKind,
        DataId,
        &[DataId],
        &'a [u8],
        &'s [CoveredSpan],
    ) -> Result<VerifiedSpans<'a, 's>, E2eError>;
    type CheckIntegritySpansFn = fn(FrameKind, &[u8], &[CoveredSpan]) -> Result<(), E2eError>;
    type ProtectOriginSpansFn = fn(
        OriginKind,
        DataId,
        SequenceStamp,
        &[u8],
        &[CoveredSpan],
    ) -> Result<ProtectedHeader, E2eError>;
    type ProtectReplySpansFn =
        fn(&ReplyDescriptor, &[u8], &[CoveredSpan]) -> Result<ProtectedHeader, E2eError>;
    type AdmitFn = for<'a> fn(
        &mut ReplayWindow,
        SlotExpectation<'_>,
        &'a [u8],
    ) -> Result<AdmittedFrame<'a>, AdmitError>;
    type JudgeFn = fn(
        &mut ReplayWindow,
        ReplayRoute,
        SequenceCounter,
    ) -> Result<ReplayDelivery, ReplayRefusal>;

    let verify_fn: VerifySerializedFn = E2eProfile1::verify_serialized;
    let verify_spans_fn: VerifySpansFn = E2eProfile1::verify_spans;
    let check_spans_fn: CheckIntegritySpansFn = E2eProfile1::check_integrity_spans;
    let protect_origin_spans_fn: ProtectOriginSpansFn = E2eProfile1::protect_origin_spans;
    let protect_reply_spans_fn: ProtectReplySpansFn = E2eProfile1::protect_reply_spans;
    let admit_fn: AdmitFn = ReplayWindow::admit;
    let judge_fn: JudgeFn = ReplayWindow::judge;
    let stamp_fn: fn(&[u8]) -> Option<SequenceStamp> = E2eProfile1::extract_stamp;
    let crc_fn: fn(FrameKind, &[u8]) -> Option<u64> = E2eProfile1::stored_crc;
    let bytes_fn: fn(&ProtectedHeader) -> &[u8] = ProtectedHeader::as_bytes;

    let zero = FIRST?;
    let next = SequenceCounter::new(1)?;
    assert!(verify_fn(FrameKind::Topic, ID, &[ID], &[]).is_err());
    assert!(verify_spans_fn(FrameKind::Topic, ID, &[ID], &[], &[]).is_err());
    assert!(check_spans_fn(FrameKind::Topic, &[], &[]).is_err());
    let mut win = ReplayWindow::start(zero);
    let slot = SlotExpectation {
        route: ReplayRoute::Topic,
        incarnation: EPOCH_ZERO,
        source_id: ID,
        declared: &[ID],
    };
    assert!(admit_fn(&mut win, slot, &[]).is_err());
    assert!(judge_fn(&mut win, ReplayRoute::Topic, next).is_ok());
    assert!(stamp_fn(&[]).is_none());
    assert!(crc_fn(FrameKind::Topic, &[]).is_none());
    let header = protect_origin_spans_fn(
        OriginKind::Topic,
        ID,
        SequenceStamp::new(zero, EPOCH_ZERO),
        &[],
        &[],
    )?;
    assert_eq!(bytes_fn(&header).len(), 32);
    let reply = ReplyDescriptor {
        server_id: ID,
        client_id: ID,
        sent_stamp: SequenceStamp::new(zero, EPOCH_ZERO),
        outcome: ReplyOutcome::Value,
    };
    assert_eq!(protect_reply_spans_fn(&reply, &[], &[])?.byte_len(), 48);
    Ok(())
}

/// Compiles only if the payload borrows the frame rather than the view.
fn payload_outlives_the_view<'a>(view: VerifiedPayload<'a>) -> &'a [u8] {
    view.payload()
}

/// Compiles only if a verified span slice borrows the frame rather than the view or span table.
fn span_outlives_the_view<'a>(view: VerifiedSpans<'a, '_>, idx: usize) -> Option<&'a [u8]> {
    view.span(idx)
}

// Usable in constants.
const FIRST: Result<SequenceCounter, E2eError> = SequenceCounter::new(0);
const EPOCH_ZERO: Incarnation = match Incarnation::new(0) {
    Ok(zero) => zero,
    Err(_) => panic!(),
};
const HEADER_LEN: usize = FrameKind::Request.header_size();
const VALUE_ROW: ResponseFields = ReplyOutcome::Value.to_fields();

type TestResult = Result<(), Box<dyn Error>>;

const ID: DataId = DataId::new(0x1122_3344);

fn stamp(counter: u64, incarnation: u128) -> Result<SequenceStamp, E2eError> {
    let counter = SequenceCounter::new(counter)?;
    Ok(SequenceStamp::new(counter, Incarnation::new(incarnation)?))
}

fn topic_frame(counter: u64, incarnation: u128, payload: &[u8]) -> Result<Vec<u8>, E2eError> {
    let stamp = stamp(counter, incarnation)?;
    let header = E2eProfile1::protect_origin(OriginKind::Topic, ID, stamp, payload)?;
    Ok([header.as_bytes(), payload].concat())
}

fn topic_slot(incarnation: u128) -> Result<SlotExpectation<'static>, E2eError> {
    Ok(SlotExpectation {
        route: ReplayRoute::Topic,
        incarnation: Incarnation::new(incarnation)?,
        source_id: ID,
        declared: &[ID],
    })
}

#[test]
fn constants_are_usable() {
    assert_eq!(FIRST.map(SequenceCounter::get), Ok(0));
    assert_eq!(HEADER_LEN, 48);
    assert_eq!(VALUE_ROW.decode(), Ok(ReplyOutcome::Value));
}

/// Every refusal that comes before the replay check leaves the window alone,
/// for every corrupted octet and for a wrong identity or incarnation.
#[test]
fn late_refusals_never_advance_the_window() -> TestResult {
    let fresh = || SequenceCounter::new(5).map(ReplayWindow::start);
    let mut window = fresh()?;
    let slot = topic_slot(9)?;
    let intact = topic_frame(1_000, 9, b"payload")?;

    for index in 0..intact.len() {
        let mut corrupted = intact.clone();
        corrupted[index] ^= 0x40;
        let refused = window.admit(slot, &corrupted);
        assert_eq!(refused, Err(AdmitError::Frame(E2eError::Corrupt)));
    }
    for length in 0..intact.len() {
        let refused = window.admit(slot, &intact[..length]);
        assert_eq!(refused, Err(AdmitError::Frame(E2eError::Corrupt)));
    }
    let undeclared = SlotExpectation {
        declared: &[],
        ..slot
    };
    let others = [ID, DataId::new(1)];
    let mismatched = SlotExpectation {
        source_id: DataId::new(1),
        declared: &others,
        ..slot
    };
    let restarted = topic_slot(8)?;
    for (slot, error) in [
        (undeclared, AdmitError::Frame(E2eError::UndeclaredId)),
        (mismatched, AdmitError::Frame(E2eError::IdentityMismatch)),
        (
            restarted,
            AdmitError::OtherIncarnation(Incarnation::new(9)?),
        ),
    ] {
        assert_eq!(window.admit(slot, &intact), Err(error));
    }
    assert_eq!(window, fresh()?);

    // The same frame is still deliverable afterwards.
    assert_eq!(window.admit(slot, &intact)?.payload(), b"payload");
    assert_eq!(window.high().get(), 1_000);
    Ok(())
}

/// A replay refusal keeps both marks. Only a late topic changes the mask, by
/// its own counter, because the specification marks it without delivery.
#[test]
fn replay_refusals_never_move_the_marks() -> TestResult {
    let mut window = ReplayWindow::start(SequenceCounter::new(100)?);
    let slot = topic_slot(9)?;
    assert!(window.admit(slot, &topic_frame(200, 9, b"")?).is_ok());
    assert!(window.admit(slot, &topic_frame(203, 9, b"")?).is_ok());
    for (counter, refusal, mask_changes) in [
        (99, ReplayRefusal::BelowFloor, false),
        (139, ReplayRefusal::OutOfWindow, false),
        (200, ReplayRefusal::Duplicate, false),
        (201, ReplayRefusal::LateTopic, true),
        (201, ReplayRefusal::Duplicate, false),
    ] {
        let (floor, high, mask) = (window.floor(), window.high(), window.seen_mask());
        let frame = topic_frame(counter, 9, b"")?;
        assert_eq!(window.admit(slot, &frame), Err(AdmitError::Replay(refusal)));
        assert_eq!((window.floor(), window.high()), (floor, high));
        assert_eq!(window.seen_mask() != mask, mask_changes);
    }
    // Direct judge late-topic transition: marks the missing counter without moving floor/high,
    // and repeating the same counter is then refused as Duplicate with no further mask change.
    let mut direct = ReplayWindow::start(SequenceCounter::new(10)?);
    let _ = direct.judge(ReplayRoute::Topic, SequenceCounter::new(13)?)?;
    assert!(direct.is_missing(SequenceCounter::new(11)?));
    let before_late = (direct.floor(), direct.high(), direct.seen_mask());
    assert_eq!(
        direct.judge(ReplayRoute::Topic, SequenceCounter::new(11)?),
        Err(ReplayRefusal::LateTopic)
    );
    assert_eq!(
        (direct.floor(), direct.high()),
        (before_late.0, before_late.1)
    );
    assert_ne!(direct.seen_mask(), before_late.2);
    assert!(!direct.is_missing(SequenceCounter::new(11)?));
    let after_late_mask = direct.seen_mask();
    assert_eq!(
        direct.judge(ReplayRoute::Topic, SequenceCounter::new(11)?),
        Err(ReplayRefusal::Duplicate)
    );
    assert_eq!(direct.seen_mask(), after_late_mask);
    Ok(())
}

/// Positive single-move controls paired with the `E0382` `compile_fail` doctests.
#[test]
fn move_only_owners_move_once() -> TestResult {
    let window = ReplayWindow::start(SequenceCounter::new(10)?);
    let moved_window = window;
    assert_eq!(moved_window.high().get(), 10);
    let source = CanonicalEndpoint {
        authority: b"veh.example",
        type_id: 0x1234,
        instance_id: 1,
        major_version: 2,
        resource_id: 0x8001,
    };
    let bytes = DataIdTuple::for_publish(source, 0x8001)?.materialize();
    let moved_bytes = bytes;
    assert!(!moved_bytes.as_bytes().is_empty());
    Ok(())
}

#[test]
fn verified_view_borrows_the_frame() -> TestResult {
    let frame = topic_frame(3, 4, b"abc")?;
    let ids = vec![ID];
    let view = E2eProfile1::verify_serialized(FrameKind::Topic, ID, &ids, &frame)?;
    drop(ids);
    assert!(core::ptr::eq(payload_outlives_the_view(view), &frame[32..]));

    let spans = vec![CoveredSpan { offset: 0, len: 3 }];
    let span_view = E2eProfile1::verify_spans(FrameKind::Topic, ID, &[ID], &frame, &spans)?;
    let borrowed = span_outlives_the_view(span_view, 0).ok_or("missing span")?;
    drop(spans);
    assert!(core::ptr::eq(borrowed, &frame[32..]));
    Ok(())
}

/// `Debug` of a frame, or of anything holding one, shows only payload lengths.
#[test]
fn debug_does_not_reveal_the_payload() -> TestResult {
    #[derive(Debug)]
    struct Holder<'a, 's> {
        verified: VerifiedPayload<'a>,
        verified_spans: VerifiedSpans<'a, 's>,
        admitted: AdmittedFrame<'a>,
        covered: CoveredFrame<'a>,
        block: Crc64Block<'a>,
        running: Crc64Xz,
        header: ProtectedHeader,
    }
    fn holder<'a, 's>(
        secret: &'a [u8],
        frame: &'a [u8],
        spans: &'s [CoveredSpan],
    ) -> Result<Holder<'a, 's>, Box<dyn Error>> {
        let mut window = ReplayWindow::start(SequenceCounter::new(1)?);
        Ok(Holder {
            verified: E2eProfile1::verify_serialized(FrameKind::Topic, ID, &[ID], frame)?,
            verified_spans: E2eProfile1::verify_spans(FrameKind::Topic, ID, &[ID], frame, spans)?,
            admitted: window.admit(topic_slot(4)?, frame)?,
            covered: CoveredFrame {
                frame,
                payload: secret,
            },
            block: Crc64Block::seal(b"head", secret),
            running: Crc64Xz::initial().update(secret),
            header: E2eProfile1::protect_origin(OriginKind::Topic, ID, stamp(3, 4)?, secret)?,
        })
    }
    let (first, second) = (b"token-AAAA", b"token-ZZZZ");
    let spans = [
        CoveredSpan { offset: 0, len: 5 },
        CoveredSpan { offset: 5, len: 5 },
    ];
    let frames = (topic_frame(3, 4, first)?, topic_frame(3, 4, second)?);
    let (left, right) = (
        holder(first, &frames.0, &spans)?,
        holder(second, &frames.1, &spans)?,
    );
    assert!(left.verified != right.verified);
    assert!(left.verified_spans != right.verified_spans);
    assert_eq!(left.admitted.payload(), first);
    assert_eq!(left.covered.payload, first);
    assert!(left.block.verify());
    assert_ne!(left.running.finalize(), right.running.finalize());
    assert_eq!(left.header.byte_len(), right.header.byte_len());
    assert!(format!("{left:?}") == format!("{right:?}"));
    assert!(format!("{left:#?}") == format!("{right:#?}"));
    assert!(format!("{:?}", left.verified).contains("payload_len: 10"));
    assert!(format!("{:?}", left.verified_spans).contains("span_count: 2"));
    Ok(())
}

/// `VerifiedSpans` equality and hashing depend only on verified header, span
/// layout, and covered span octets; unverified gap bytes are never compared or
/// fed to a `Hasher`.
#[test]
fn verified_spans_eq_and_hash_ignore_unverified_gaps() -> TestResult {
    use core::hash::Hasher;

    #[derive(Default)]
    struct ByteRecorder(Vec<u8>);

    impl Hasher for ByteRecorder {
        fn write(&mut self, data: &[u8]) {
            self.0.extend_from_slice(data);
        }

        fn finish(&self) -> u64 {
            0
        }
    }

    let record = |view: &VerifiedSpans<'_, '_>| {
        let mut recorder = ByteRecorder::default();
        view.hash(&mut recorder);
        recorder.0
    };

    let spans = [
        CoveredSpan { offset: 0, len: 1 },
        CoveredSpan { offset: 7, len: 1 },
    ];
    let st = stamp(42, 1)?;
    let gap_a = [0xaa; 6];
    let gap_b = [0x55; 6];
    let gap_sentinel = [0xde, 0xad, 0xbe, 0xef, 0xca, 0xfe];
    let payload_a = [b'A', 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, b'B'];
    let payload_b = [b'A', 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, b'B'];
    let payload_s = [
        b'A',
        gap_sentinel[0],
        gap_sentinel[1],
        gap_sentinel[2],
        gap_sentinel[3],
        gap_sentinel[4],
        gap_sentinel[5],
        b'B',
    ];
    let header = E2eProfile1::protect_origin_spans(OriginKind::Topic, ID, st, &payload_a, &spans)?;
    let frame_a = [header.as_bytes(), &payload_a].concat();
    let frame_b = [header.as_bytes(), &payload_b].concat();
    let frame_s = [header.as_bytes(), &payload_s].concat();

    let view_a = E2eProfile1::verify_spans(FrameKind::Topic, ID, &[ID], &frame_a, &spans)?;
    let view_b = E2eProfile1::verify_spans(FrameKind::Topic, ID, &[ID], &frame_b, &spans)?;
    let view_s = E2eProfile1::verify_spans(FrameKind::Topic, ID, &[ID], &frame_s, &spans)?;
    assert_eq!(view_a, view_b);
    assert_eq!(view_a, view_s);

    let stream_a = record(&view_a);
    let stream_b = record(&view_b);
    let stream_s = record(&view_s);
    assert_eq!(stream_a, stream_b);
    assert_eq!(stream_a, stream_s);
    assert!(!stream_a.windows(gap_a.len()).any(|w| w == gap_a));
    assert!(!stream_b.windows(gap_b.len()).any(|w| w == gap_b));
    assert!(!stream_s
        .windows(gap_sentinel.len())
        .any(|w| w == gap_sentinel));

    // Empty span table over a non-empty payload must ignore every payload byte.
    let empty_hdr = E2eProfile1::protect_origin_spans(OriginKind::Topic, ID, st, &[0xaa; 16], &[])?;
    let empty_a = [empty_hdr.as_bytes(), &[0xaa; 16]].concat();
    let empty_b = [empty_hdr.as_bytes(), &[0x55; 16]].concat();
    let empty_view_a = E2eProfile1::verify_spans(FrameKind::Topic, ID, &[ID], &empty_a, &[])?;
    let empty_view_b = E2eProfile1::verify_spans(FrameKind::Topic, ID, &[ID], &empty_b, &[])?;
    assert_eq!(empty_view_a, empty_view_b);
    let empty_stream_a = record(&empty_view_a);
    let empty_stream_b = record(&empty_view_b);
    assert_eq!(empty_stream_a, empty_stream_b);
    assert!(!empty_stream_a.windows(6).any(|w| w == gap_a));
    assert!(!empty_stream_b.windows(6).any(|w| w == gap_b));
    Ok(())
}

/// Every legal row round-trips, and each illegal field is named.
#[test]
fn reply_rows_round_trip() {
    for result in 0..=4 {
        for status in [0, 1, 9, 10, 11, 16, 17, 0xffff] {
            for refusal in 0..=8 {
                let row = ResponseFields {
                    result,
                    status,
                    refusal,
                };
                match row.decode() {
                    Ok(outcome) => assert_eq!(outcome.to_fields(), row),
                    Err(E2eError::InvalidResultCode) => assert_eq!(result, 4),
                    Err(E2eError::InvalidStatusCode) => assert!(match result {
                        0 => status != 0,
                        1 => status == 0 || status > 16,
                        _ => status != 10,
                    }),
                    Err(error) => {
                        assert_eq!(error, E2eError::InvalidRefusalCode);
                        assert_eq!(result > 1, refusal == 0 || (result > 1 && refusal > 7));
                    }
                }
            }
        }
    }
}

/// `65539 as u16` is `3`. The outer status must not be narrowed that way.
#[test]
fn outer_status_is_compared_without_narrowing() -> TestResult {
    let sent_stamp = stamp(1, 2)?;
    let refused = RefusalCode::from_code(UCode::InvalidArgument).ok_or("not a refusal")?;
    let reply = ReplyDescriptor {
        server_id: ID,
        client_id: DataId::new(9),
        sent_stamp,
        outcome: ReplyOutcome::Failed(refused),
    };
    let frame = E2eProfile1::protect_reply(&reply, b"")?;
    let answer = E2eProfile1::verify_serialized(FrameKind::Response, ID, &[ID], frame.as_bytes())?;
    for (outer, echo) in [
        (3, Ok(())),
        (65_539, Err(EchoError::StatusMismatch)),
        (-1, Err(EchoError::StatusMismatch)),
    ] {
        let call = ReplyExpectation {
            client_id: DataId::new(9),
            sent_stamp,
            outer_commstatus: UStatusCode::from_raw(outer),
        };
        assert_eq!(answer.check_echo(&call), echo);
    }
    Ok(())
}

fn assert_nonempty_display<T: Display>(values: impl IntoIterator<Item = T>) {
    for value in values {
        assert!(!value.to_string().is_empty());
    }
}

#[test]
fn incarnation_errors_identify_the_received_epoch() -> Result<(), E2eError> {
    let a = AdmitError::OtherIncarnation(EPOCH_ZERO);
    let b = AdmitError::OtherIncarnation(Incarnation::new(9)?);
    let c = AdmitError::OtherIncarnation(Incarnation::new(0xffff_ffff_ffff_ffff_ffff)?);
    assert_eq!(
        a.to_string(),
        "frame is from another sender incarnation 0x00000000000000000000"
    );
    assert_eq!(
        b.to_string(),
        "frame is from another sender incarnation 0x00000000000000000009"
    );
    assert_eq!(
        c.to_string(),
        "frame is from another sender incarnation 0xffffffffffffffffffff"
    );
    assert_ne!(a.to_string(), b.to_string());
    assert!(a.source().is_none());
    Ok(())
}

#[test]
fn composite_and_numeric_display_text() -> TestResult {
    let min_stamp = stamp(0, 0)?;
    let max_stamp = stamp(0xffff_ffff_ffff, 0xffff_ffff_ffff_ffff_ffff)?;
    assert_eq!(min_stamp.to_string(), "0@0");
    assert_eq!(
        max_stamp.to_string(),
        "281474976710655@1208925819614629174706175"
    );

    let counter_val = 42u64;
    let counter = SequenceCounter::new(counter_val)?;
    assert_eq!(format!("{counter}"), format!("{counter_val}"));
    let start_val = 1_000u64;
    let start = StartMillis::new(start_val)?;
    assert_eq!(format!("{start}"), format!("{start_val}"));
    let inc_val = 0x1234_5678_9abc_def0_u128;
    let inc = Incarnation::new(inc_val)?;
    assert_eq!(format!("{inc}"), format!("{inc_val}"));

    assert_eq!(ReplyOutcome::Value.to_string(), "value");

    let invalid_arg = RefusalCode::from_code(UCode::InvalidArgument).ok_or("missing code")?;
    assert_eq!(
        ReplyOutcome::Failed(invalid_arg).to_string(),
        "failed: INVALID_ARGUMENT"
    );
    for raw in 1..=16i32 {
        let code = UCode::from_i32(raw).ok_or("missing UCode")?;
        let refusal = RefusalCode::from_code(code).ok_or("missing RefusalCode")?;
        let outcome = ReplyOutcome::Failed(refusal);
        assert_eq!(outcome.to_string(), format!("failed: {}", code.as_str()));
    }

    assert_eq!(
        ReplyOutcome::FinalRefusal(RefusalKind::Stale).to_string(),
        "final refusal: stale"
    );
    assert_eq!(
        ReplyOutcome::AdvisoryRefusal(RefusalKind::Retired).to_string(),
        "advisory refusal: retired incarnation"
    );
    for code in 1..=7u8 {
        let kind = RefusalKind::from_wire_code(code).ok_or("missing RefusalKind")?;
        let final_r = ReplyOutcome::FinalRefusal(kind);
        let advisory_r = ReplyOutcome::AdvisoryRefusal(kind);
        assert_eq!(final_r.to_string(), format!("final refusal: {kind}"));
        assert_eq!(advisory_r.to_string(), format!("advisory refusal: {kind}"));
        assert_nonempty_display([kind]);
    }

    assert_nonempty_display([FrameKind::Topic, FrameKind::Request, FrameKind::Response]);
    assert_nonempty_display([OriginKind::Topic, OriginKind::Request]);
    assert_nonempty_display([ReplayRoute::Topic, ReplayRoute::Request]);
    Ok(())
}

#[test]
fn errors_display_text_and_sources() {
    assert_nonempty_display([
        E2eError::Corrupt,
        E2eError::UndeclaredId,
        E2eError::IdentityMismatch,
        E2eError::ExtentOverflow,
        E2eError::CounterOutOfRange,
        E2eError::StartOutOfRange,
        E2eError::IncarnationOutOfRange,
        E2eError::InvalidResultCode,
        E2eError::InvalidStatusCode,
        E2eError::InvalidRefusalCode,
        E2eError::InvalidSpan,
    ]);
    assert_nonempty_display([
        ReplayRefusal::BelowFloor,
        ReplayRefusal::OutOfWindow,
        ReplayRefusal::Duplicate,
        ReplayRefusal::LateTopic,
        ReplayRefusal::Stale,
        ReplayRefusal::Retired,
        ReplayRefusal::Older,
        ReplayRefusal::Contended,
    ]);
    assert_nonempty_display([
        EchoError::NotAResponse,
        EchoError::ClientMismatch,
        EchoError::StampMismatch,
        EchoError::StatusMismatch,
    ]);
    assert_nonempty_display([
        EndpointError::AuthorityTooLong,
        EndpointError::AuthorityNotAscii,
        EndpointError::InvalidAuthority,
        EndpointError::ReservedType,
        EndpointError::ReservedInstance,
        EndpointError::ReservedMajorVersion,
        EndpointError::ReservedResource,
    ]);
    assert_nonempty_display([
        DataIdError::UnknownKind,
        DataIdError::MissingSink,
        DataIdError::UnexpectedSink,
        DataIdError::SourceResource,
        DataIdError::RouteResource,
        DataIdError::SinkResource,
        DataIdError::Source(EndpointError::ReservedType),
        DataIdError::Sink(EndpointError::ReservedType),
    ]);
    assert_nonempty_display([
        AdmitError::Frame(E2eError::Corrupt),
        AdmitError::OtherIncarnation(EPOCH_ZERO),
        AdmitError::Replay(ReplayRefusal::Duplicate),
    ]);
    assert!(AdmitError::Frame(E2eError::Corrupt).source().is_none());
    assert!(AdmitError::OtherIncarnation(EPOCH_ZERO).source().is_none());
    assert!(AdmitError::Replay(ReplayRefusal::Duplicate)
        .source()
        .is_none());
    assert_eq!(DataId::new(0xab).to_string(), "0x000000ab");
    assert_eq!(DataId::new(0xfedc_ba98).to_string(), "0xfedcba98");
    // Both nested Data-ID endpoint errors expose the endpoint's own reason as their one source.
    let nested_src = DataIdError::Source(EndpointError::AuthorityTooLong);
    assert_eq!(
        nested_src.source().map(ToString::to_string),
        Some(EndpointError::AuthorityTooLong.to_string())
    );
    let nested_sink = DataIdError::Sink(EndpointError::ReservedType);
    assert_eq!(
        nested_sink.source().map(ToString::to_string),
        Some(EndpointError::ReservedType.to_string())
    );
}
