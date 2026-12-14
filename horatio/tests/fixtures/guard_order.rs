//! Compile-only controls for destructor order; no scheduler or primitive model.

use std::sync::{LockResult, Mutex, MutexGuard, PoisonError, mpsc::Receiver};

pub fn release_before_wait(mutex: &Mutex<bool>, notice: &Receiver<()>) {
    {
        let mut guard = match mutex.lock() {
            Ok(acquired) => acquired,
            Err(_) => return,
        };
        *guard = true;
    }
    let _ = notice.recv();
}

pub fn release_after_wait(mutex: &Mutex<bool>, notice: &Receiver<()>) {
    let mut guard = match mutex.lock() {
        Ok(acquired) => acquired,
        Err(_) => return,
    };
    *guard = true;
    let _ = notice.recv();
}

pub fn wait_with_incoming_guard(mut guard: MutexGuard<'_, bool>, notice: &Receiver<()>) {
    *guard = true;
    let _ = notice.recv();
}

pub fn indirect(callback: fn()) {
    callback();
}

pub fn wait_with_incoming_result(result: LockResult<MutexGuard<'_, bool>>, notice: &Receiver<()>) {
    let _ = notice.recv();
    drop(result);
}

pub fn move_poisoned_guard(error: PoisonError<MutexGuard<'_, bool>>) -> PoisonError<MutexGuard<'_, bool>> {
    let moved = error;
    moved
}

pub fn swap_guards<'a>(
    first: MutexGuard<'a, bool>,
    second: MutexGuard<'a, bool>,
) -> (MutexGuard<'a, bool>, MutexGuard<'a, bool>) {
    (second, first)
}

pub fn relay_lock_result(result: LockResult<MutexGuard<'_, bool>>) -> LockResult<MutexGuard<'_, bool>> {
    match result {
        Ok(guard) => Ok(guard),
        Err(error) => Err(error),
    }
}
