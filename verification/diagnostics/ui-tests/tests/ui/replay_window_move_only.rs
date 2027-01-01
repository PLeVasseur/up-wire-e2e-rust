// SPDX-License-Identifier: Apache-2.0
use up_wire_e2e::{ReplayWindow, SequenceCounter};

fn assert_clone<T: Clone>() {}
fn assert_copy<T: Copy>() {}

fn use_after_move(window: ReplayWindow) {
    let moved = window;
    let _again = window;
    let _ = moved;
}

fn clone_method_rejected() {
    let counter = SequenceCounter::new(10).unwrap();
    let window = ReplayWindow::start(counter);
    let _dup = window.clone();
}

fn main() {
    assert_clone::<ReplayWindow>();
    assert_copy::<ReplayWindow>();
    let window = ReplayWindow::start(SequenceCounter::new(1).unwrap());
    use_after_move(window);
    clone_method_rejected();
}
