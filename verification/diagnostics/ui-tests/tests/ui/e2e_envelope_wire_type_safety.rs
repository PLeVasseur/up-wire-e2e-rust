// SPDX-License-Identifier: Apache-2.0
use up_core::wire::{decode_framed, encode_framed, WireCodec, WireEnvelope};
use up_core::{UStatusCode, WireFormatId};
use up_wire_e2e::{
    DataId, E2eEnvelope, E2eProfile1, Incarnation, OriginKind, SequenceCounter, SequenceStamp,
};

struct U32Codec;
impl WireCodec for U32Codec {
    type Message = u32;

    fn wire_format(&self) -> WireFormatId {
        WireFormatId(1)
    }

    fn encode(&self, msg: &u32, out: &mut [u8]) -> Result<usize, UStatusCode> {
        let bytes = msg.to_be_bytes();
        let dst = out.get_mut(..4).ok_or(UStatusCode::RESOURCE_EXHAUSTED)?;
        dst.copy_from_slice(&bytes);
        Ok(4)
    }

    fn decode_into(&self, bytes: &[u8], out: &mut u32) -> Result<(), UStatusCode> {
        let raw: [u8; 4] = bytes.try_into().map_err(|_| UStatusCode::INVALID_ARGUMENT)?;
        *out = u32::from_be_bytes(raw);
        Ok(())
    }
}

fn encode_with_envelope<C: WireCodec, E: WireEnvelope>(
    codec: &C,
    envelope: &E,
    msg: &C::Message,
    out: &mut [u8],
) -> Result<usize, UStatusCode> {
    encode_framed(codec, envelope, msg, out)
}

fn decode_with_envelope<C: WireCodec, E: WireEnvelope>(
    codec: &C,
    envelope: &E,
    frame: &[u8],
    out: &mut C::Message,
) -> Result<(), UStatusCode> {
    decode_framed(codec, envelope, frame, out)
}

fn seal_with_envelope<E: WireEnvelope>(
    envelope: &E,
    header: &mut [u8],
    payload: &[u8],
    trailer: &mut [u8],
) -> Result<(), UStatusCode> {
    envelope.seal(header, payload, trailer)
}

fn envelope_declared_cannot_escape(stamp: SequenceStamp) -> E2eEnvelope<'static> {
    let declared = [DataId::new(1)];
    E2eEnvelope::origin(OriginKind::Topic, DataId::new(1), &declared, stamp)
}

fn envelope_verify_cannot_escape(env: &E2eEnvelope<'_>) -> &'static [u8] {
    let frame = [0u8; 40];
    env.verify(&frame).unwrap()
}

fn main() {
    let stamp = SequenceStamp::new(
        SequenceCounter::new(1).unwrap(),
        Incarnation::new(2).unwrap(),
    );
    let _ = envelope_declared_cannot_escape(stamp);

    let id = DataId::new(1);
    let declared = [id];
    let env = E2eEnvelope::origin(OriginKind::Topic, id, &declared, stamp);
    let _ = envelope_verify_cannot_escape(&env);
    let _bad_reply = E2eEnvelope::reply(OriginKind::Topic, &declared);

    let mut buf = [0u8; 64];
    let hdr = [0u8; 32];
    let mut trl = [];
    let mut out_u64 = 0u64;

    let _ = E2eProfile1.verify(&buf);
    let _ = seal_with_envelope(&env, &hdr, b"hi", &mut trl);
    let _ = encode_with_envelope(&U32Codec, &env, &42u64, &mut buf);
    let _ = decode_with_envelope(&U32Codec, &env, &buf, &mut out_u64);
}
