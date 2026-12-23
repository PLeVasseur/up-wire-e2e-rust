// SPDX-License-Identifier: Apache-2.0
#![cfg(test)]
// A wrong index or constant should fail the test or the build.
#![allow(clippy::indexing_slicing, clippy::panic, clippy::type_complexity)]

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
use up_core::{RefusalCode, UCode, UStatusCode};
use up_wire_e2e::{
    AdmitError, AdmittedFrame, CanonicalEndpoint, CoveredFrame, Crc64Block, Crc64Xz, DataId,
    DataIdError, DataIdTuple, DataIdTupleBytes, E2eError, E2eProfile1, EchoError, EncodedEndpoint,
    EndpointError, FrameKind, Incarnation, OriginKind, ProtectedHeader, RefusalKind,
    ReplayDelivery, ReplayRefusal, ReplayRoute, ReplayWindow, ReplyDescriptor, ReplyExpectation,
    ReplyOutcome, ResponseFields, RouteResources, SequenceCounter, SequenceStamp, SlotExpectation,
    StartMillis, VerifiedPayload,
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
    Crc64Block<'static>, Crc64Xz, DataId, DataIdError, DataIdTuple<'static>, DataIdTupleBytes,
    E2eError, E2eProfile1, EchoError, EncodedEndpoint<'static>, EndpointError, FrameKind,
    Incarnation, OriginKind, ProtectedHeader, RefusalKind, ReplayDelivery, ReplayRefusal,
    ReplayRoute, ReplayWindow, ReplyDescriptor, ReplyExpectation, ReplyOutcome, ResponseFields,
    RouteResources, SequenceCounter, SequenceStamp, SlotExpectation<'static>, StartMillis,
    VerifiedPayload<'static>
    => Send + Sync + Debug + PartialEq + Eq + Hash
);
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
    Crc64Block<'static>, Crc64Xz, DataId, DataIdError, DataIdTuple<'static>, E2eError,
    E2eProfile1, EchoError, EncodedEndpoint<'static>, EndpointError, FrameKind, Incarnation,
    OriginKind, ProtectedHeader, RefusalKind, ReplayDelivery, ReplayRefusal, ReplayRoute,
    ReplyDescriptor, ReplyExpectation, ReplyOutcome, ResponseFields, RouteResources,
    SequenceCounter, SequenceStamp, SlotExpectation<'static>, StartMillis, VerifiedPayload<'static>
    => 64
);

// The replay window is receiver state: one owner, never duplicated.
assert_not_impl!(ReplayWindow: Copy);
assert_not_impl!(ReplayWindow: Clone);
// 292 octets, never duplicated by an assignment.
assert_not_impl!(DataIdTupleBytes: Copy);
assert_not_impl!(DataIdTupleBytes: Clone);

// Exact signatures. Views borrow the frame, not the ID list or the window.
const _: for<'a> fn(
    FrameKind,
    DataId,
    &[DataId],
    &'a [u8],
) -> Result<VerifiedPayload<'a>, E2eError> = E2eProfile1::verify_serialized;
const _: for<'a> fn(
    &mut ReplayWindow,
    SlotExpectation<'_>,
    &'a [u8],
) -> Result<AdmittedFrame<'a>, AdmitError> = ReplayWindow::admit;
const _: fn(
    &mut ReplayWindow,
    ReplayRoute,
    SequenceCounter,
) -> Result<ReplayDelivery, ReplayRefusal> = ReplayWindow::judge;
const _: fn(&[u8]) -> Option<SequenceStamp> = E2eProfile1::extract_stamp;
const _: fn(FrameKind, &[u8]) -> Option<u64> = E2eProfile1::stored_crc;
const _: fn(&ProtectedHeader) -> &[u8] = ProtectedHeader::as_bytes;

/// Compiles only if the payload borrows the frame rather than the view.
fn payload_outlives_the_view<'a>(view: VerifiedPayload<'a>) -> &'a [u8] {
    view.payload()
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
    Ok(())
}

/// `Debug` of a frame, or of anything holding one, shows only payload lengths.
#[test]
fn debug_does_not_reveal_the_payload() -> TestResult {
    #[derive(Debug)]
    #[allow(dead_code)]
    struct Holder<'a> {
        verified: VerifiedPayload<'a>,
        admitted: AdmittedFrame<'a>,
        covered: CoveredFrame<'a>,
        block: Crc64Block<'a>,
        running: Crc64Xz,
        header: ProtectedHeader,
    }
    fn holder<'a>(secret: &'a [u8], frame: &'a [u8]) -> Result<Holder<'a>, Box<dyn Error>> {
        let mut window = ReplayWindow::start(SequenceCounter::new(1)?);
        Ok(Holder {
            verified: E2eProfile1::verify_serialized(FrameKind::Topic, ID, &[ID], frame)?,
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
    let frames = (topic_frame(3, 4, first)?, topic_frame(3, 4, second)?);
    let (left, right) = (holder(first, &frames.0)?, holder(second, &frames.1)?);
    assert!(left.verified != right.verified);
    assert!(format!("{left:?}") == format!("{right:?}"));
    assert!(format!("{left:#?}") == format!("{right:#?}"));
    assert!(format!("{:?}", left.verified).contains("payload_len: 10"));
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

fn assert_padded<T: Display>(values: impl IntoIterator<Item = T>) {
    for value in values {
        let text = value.to_string();
        assert!(!text.is_empty());
        assert_eq!(format!("{value:>96}"), format!("{text:>96}"));
        assert_eq!(format!("{value:*<96}"), format!("{text:*<96}"));
        assert_eq!(format!("{value:.^96}"), format!("{text:.^96}"));
        assert_eq!(format!("{value:>96.12}"), format!("{text:>96.12}"));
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
    assert_padded([a, b, c]);
    assert!(a.source().is_none());
    Ok(())
}

#[test]
fn composite_and_numeric_display_honour_formatting() -> TestResult {
    let min_stamp = stamp(0, 0)?;
    let max_stamp = stamp(0xffff_ffff_ffff, 0xffff_ffff_ffff_ffff_ffff)?;
    assert_eq!(min_stamp.to_string(), "0@0");
    assert_eq!(
        max_stamp.to_string(),
        "281474976710655@1208925819614629174706175"
    );
    assert_padded([min_stamp, max_stamp]);

    // Numeric wrappers forward integer formatting flags to their primitive.
    let counter_val = 42u64;
    let counter = SequenceCounter::new(counter_val)?;
    assert_eq!(format!("{counter}"), format!("{counter_val}"));
    assert_eq!(format!("{counter:>20}"), format!("{counter_val:>20}"));
    assert_eq!(format!("{counter:*<20}"), format!("{counter_val:*<20}"));
    assert_eq!(format!("{counter:.^20}"), format!("{counter_val:.^20}"));
    assert_eq!(format!("{counter:020}"), format!("{counter_val:020}"));

    let start_val = 1_000u64;
    let start = StartMillis::new(start_val)?;
    assert_eq!(format!("{start}"), format!("{start_val}"));
    assert_eq!(format!("{start:>20}"), format!("{start_val:>20}"));
    assert_eq!(format!("{start:*<20}"), format!("{start_val:*<20}"));
    assert_eq!(format!("{start:.^20}"), format!("{start_val:.^20}"));
    assert_eq!(format!("{start:020}"), format!("{start_val:020}"));

    let inc_val = 0x1234_5678_9abc_def0_u128;
    let inc = Incarnation::new(inc_val)?;
    assert_eq!(format!("{inc}"), format!("{inc_val}"));
    assert_eq!(format!("{inc:>30}"), format!("{inc_val:>30}"));
    assert_eq!(format!("{inc:*<30}"), format!("{inc_val:*<30}"));
    assert_eq!(format!("{inc:.^30}"), format!("{inc_val:.^30}"));
    assert_eq!(format!("{inc:030}"), format!("{inc_val:030}"));

    // Every legal ReplyOutcome variant: Value, all 16 failure codes, and both refusal kinds
    // for all 7 refusal codes.
    assert_eq!(ReplyOutcome::Value.to_string(), "value");
    assert_padded([ReplyOutcome::Value]);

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
        assert_padded([outcome]);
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
        assert_padded([kind]);
        assert_padded([final_r, advisory_r]);
    }

    assert_padded([FrameKind::Topic, FrameKind::Request, FrameKind::Response]);
    assert_padded([OriginKind::Topic, OriginKind::Request]);
    assert_padded([ReplayRoute::Topic, ReplayRoute::Request]);
    Ok(())
}

#[test]
fn errors_display_text_and_honour_padding() {
    assert_padded([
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
    ]);
    assert_padded([
        ReplayRefusal::BelowFloor,
        ReplayRefusal::OutOfWindow,
        ReplayRefusal::Duplicate,
        ReplayRefusal::LateTopic,
        ReplayRefusal::Stale,
        ReplayRefusal::Retired,
        ReplayRefusal::Older,
        ReplayRefusal::Contended,
    ]);
    assert_padded([
        EchoError::NotAResponse,
        EchoError::ClientMismatch,
        EchoError::StampMismatch,
        EchoError::StatusMismatch,
    ]);
    assert_padded([
        EndpointError::AuthorityTooLong,
        EndpointError::AuthorityNotAscii,
        EndpointError::ReservedType,
        EndpointError::ReservedInstance,
        EndpointError::ReservedMajorVersion,
        EndpointError::ReservedResource,
    ]);
    assert_padded([
        DataIdError::UnknownKind,
        DataIdError::MissingSink,
        DataIdError::UnexpectedSink,
        DataIdError::SourceResource,
        DataIdError::RouteResource,
        DataIdError::SinkResource,
        DataIdError::Source(EndpointError::ReservedType),
        DataIdError::Sink(EndpointError::ReservedType),
    ]);
    assert_padded([
        AdmitError::Frame(E2eError::Corrupt),
        AdmitError::OtherIncarnation(EPOCH_ZERO),
        AdmitError::Replay(ReplayRefusal::Duplicate),
    ]);
    assert!(AdmitError::Frame(E2eError::Corrupt).source().is_none());
    assert!(AdmitError::OtherIncarnation(EPOCH_ZERO).source().is_none());
    assert!(AdmitError::Replay(ReplayRefusal::Duplicate)
        .source()
        .is_none());
    assert_padded([DataId::new(0xab), DataId::new(0xfedc_ba98)]);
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
