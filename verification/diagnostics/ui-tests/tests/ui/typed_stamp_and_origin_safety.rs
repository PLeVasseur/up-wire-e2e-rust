// SPDX-License-Identifier: Apache-2.0
use up_wire_e2e::{
    DataId, E2eEnvelope, E2eProfile1, FrameKind, Incarnation, OriginKind, SequenceCounter,
    SequenceStamp,
};

fn main() {
    let counter = SequenceCounter::new(7).unwrap();
    let _bad_incarnation = Incarnation::from_start(counter, 0);

    let stamp = SequenceStamp::new(counter, Incarnation::new(2).unwrap());
    let id = DataId::new(3);
    let _swapped_args = E2eProfile1::protect_origin(OriginKind::Topic, stamp, id, b"");
    let _response_as_origin = E2eProfile1::protect_origin(FrameKind::Response, id, stamp, b"");
    let declared = [id];
    let _response_env_origin = E2eEnvelope::origin(FrameKind::Response, id, &declared, stamp);
}
