// SPDX-License-Identifier: Apache-2.0
use up_wire_e2e::DataIdTupleBytes;

fn assert_clone<T: Clone>() {}
fn assert_copy<T: Copy>() {}

fn use_after_move(bytes: DataIdTupleBytes) {
    let moved = bytes;
    let _again = bytes;
    let _ = moved;
}

fn clone_method_rejected(bytes: DataIdTupleBytes) {
    let _dup = bytes.clone();
}

fn main() {
    assert_clone::<DataIdTupleBytes>();
    assert_copy::<DataIdTupleBytes>();
    let _ = use_after_move;
    let _ = clone_method_rejected;
}
