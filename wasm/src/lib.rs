//! Lets JavaScript ask `venation::views`. Only this crate has unsafe code, to pass text across.
//!
//! JavaScript calls `room` for space, writes its question there and calls `answer`. The answer
//! starts with its length in four bytes, and JavaScript gives it back with `done`.

use std::ptr::slice_from_raw_parts_mut;

fn give(bytes: Vec<u8>) -> *mut u8 {
    Box::into_raw(bytes.into_boxed_slice()).cast()
}

/// # Safety
/// `at` has to come from `give`, with the length it had, and nobody may use it afterwards.
unsafe fn take(at: *mut u8, size: usize) -> Box<[u8]> {
    unsafe { Box::from_raw(slice_from_raw_parts_mut(at, size)) }
}

#[no_mangle]
pub extern "C" fn room(size: usize) -> *mut u8 {
    give(vec![0; size])
}

/// # Safety
/// `question` has to come from `room(size)`. This frees it.
#[no_mangle]
pub unsafe extern "C" fn answer(question: *mut u8, size: usize) -> *mut u8 {
    let question = unsafe { take(question, size) };
    let text = venation::views::reply(&question);
    let mut out = (text.len() as u32).to_le_bytes().to_vec();
    out.extend(text.into_bytes());
    give(out)
}

/// # Safety
/// `answer` has to come from the function above, and `size` is its length with the first four bytes.
#[no_mangle]
pub unsafe extern "C" fn done(answer: *mut u8, size: usize) {
    drop(unsafe { take(answer, size) });
}
