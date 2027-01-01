// SPDX-License-Identifier: Apache-2.0
use up_wire_e2e::{ReplayWindow, SequenceCounter};

fn read_private_fields(window: &ReplayWindow) -> u64 {
    window.epoch_floor ^ window.high_water ^ window.arrival_mask
}

fn main() {
    let window = ReplayWindow::start(SequenceCounter::new(1).unwrap());
    let _ = read_private_fields(&window);
}
