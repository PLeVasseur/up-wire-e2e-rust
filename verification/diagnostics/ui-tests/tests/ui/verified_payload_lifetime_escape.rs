// SPDX-License-Identifier: Apache-2.0
use up_wire_e2e::{
    AdmittedFrame, DataId, E2eProfile1, FrameKind, Incarnation, ReplayRoute, ReplayWindow,
    SequenceCounter, SlotExpectation, VerifiedPayload,
};

fn verified_cannot_escape() -> VerifiedPayload<'static> {
    let frame = [0u8; 40];
    let id = DataId::new(1);
    let declared = [id];
    E2eProfile1::verify_serialized(FrameKind::Topic, id, &declared, &frame).unwrap()
}

fn admitted_cannot_escape(window: &mut ReplayWindow) -> AdmittedFrame<'static> {
    let frame = [0u8; 40];
    let id = DataId::new(1);
    let declared = [id];
    let slot = SlotExpectation {
        route: ReplayRoute::Topic,
        incarnation: Incarnation::new(1).unwrap(),
        source_id: id,
        declared: &declared,
    };
    window.admit(slot, &frame).unwrap()
}

fn main() {
    let _ = verified_cannot_escape;
    let mut window = ReplayWindow::start(SequenceCounter::new(1).unwrap());
    let _ = admitted_cannot_escape(&mut window);
}
