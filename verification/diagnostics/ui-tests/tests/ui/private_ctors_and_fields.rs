// SPDX-License-Identifier: Apache-2.0
use up_wire_e2e::{
    AdmittedFrame, Crc64Xz, DataId, DataIdTuple, DataIdTupleBytes, E2eEnvelope, EncodedEndpoint,
    EnvelopeMode, FrameKind, Incarnation, OriginKind, ProtectedHeader, ReplayDelivery,
    ReplayWindow, SequenceCounter, SequenceStamp, StartMillis, VerifiedPayload,
};

fn forge_admitted(verified: VerifiedPayload<'_>) -> AdmittedFrame<'_> {
    AdmittedFrame {
        verified_frame: verified,
        window_delivery: ReplayDelivery {
            lost: 0,
            gap: false,
        },
    }
}

fn main() {
    let _bad_window = ReplayWindow {
        epoch_floor: 0,
        high_water: 100,
        arrival_mask: 0,
    };
    let _bad_counter = SequenceCounter { raw: u64::MAX };
    let _bad_start = StartMillis { raw: u64::MAX };
    let _bad_incarnation = Incarnation { raw: u128::MAX };
    let _bad_crc = Crc64Xz { register: 0 };
    let _bad_header = ProtectedHeader {
        raw_octets: [0u8; 48],
        header_kind: FrameKind::Topic,
    };
    let _bad_verified = VerifiedPayload {
        frame_octets: &[],
        header_kind: FrameKind::Topic,
    };
    let _bad_encoded = EncodedEndpoint {
        authority_octet_len: 255,
        authority_slice: b"UPPER.CASE",
        encoded_fields: [0xff; 7],
    };
    let _bad_tuple_bytes = DataIdTupleBytes {
        octets: [0u8; 292],
        active_len: 999,
    };
    let _bad_tuple = DataIdTuple {
        kind_wire_tag: 99,
        source_endpoint: _bad_encoded,
        route_wire_octets: [0xff, 0xff],
        sink_endpoint: None,
    };
    let stamp = SequenceStamp::new(
        SequenceCounter::new(1).unwrap(),
        Incarnation::new(2).unwrap(),
    );
    let _bad_envelope = E2eEnvelope {
        mode: EnvelopeMode::Origin {
            kind: OriginKind::Topic,
            sender_id: DataId::new(1),
            stamp,
        },
        declared: &[],
    };
    let _ = forge_admitted;
}
