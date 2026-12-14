//! Entry functions for the static mutex skeleton reader. Only the pinned Charon
//! capture compiles this file; `tests/static_locks.rs` regenerates the capture.

use std::sync::{Arc, LazyLock, Mutex};

static A: Mutex<()> = Mutex::new(());
static B: Mutex<()> = Mutex::new(());
static C: Mutex<()> = Mutex::new(());

pub fn ab() {
    let _a = A.lock().unwrap();
    let _b = B.lock().unwrap();
}

pub fn ba() {
    let b = B.lock().expect("b");
    let a = A.lock().expect("a");
    drop(a);
    drop(b);
}

pub fn c_only() {
    let c = C.lock().unwrap();
    drop(c);
}

pub fn reenter() {
    let first = A.lock().unwrap();
    let second = A.lock().unwrap();
    drop(second);
    drop(first);
}

pub fn forget_a() {
    let a = A.lock().unwrap();
    std::mem::forget(a);
}

pub fn early() {
    let a = A.lock().unwrap();
    drop(a);
}

pub fn through_local() {
    let m = &B;
    let g = m.lock().unwrap();
    drop(g);
}

pub fn moved() {
    let g = C.lock().unwrap();
    let h = g;
    drop(h);
}

static SHARED: LazyLock<Arc<Mutex<()>>> = LazyLock::new(|| Arc::new(Mutex::new(())));

pub fn behind_arc() {
    let g = SHARED.lock().unwrap();
    drop(g);
}

pub struct Pair {
    pub left: Mutex<()>,
    pub right: Mutex<()>,
}

static PAIR: Pair = Pair {
    left: Mutex::new(()),
    right: Mutex::new(()),
};

pub fn field() {
    let g = PAIR.left.lock().unwrap();
    drop(g);
}

static ROW: [Mutex<()>; 2] = [Mutex::new(()), Mutex::new(())];

pub fn indexed() {
    let g = ROW[1].lock().unwrap();
    drop(g);
}

pub fn parameter(lock: &Mutex<()>) {
    let g = lock.lock().unwrap();
    drop(g);
}

#[allow(clippy::declare_interior_mutable_const)]
const FRESH: Mutex<()> = Mutex::new(());

#[allow(clippy::borrow_interior_mutable_const, const_item_interior_mutations)]
pub fn constant() {
    drop(FRESH.lock().unwrap());
}

static ALIAS: &Mutex<()> = &A;

pub fn loaded() {
    let g = ALIAS.lock().unwrap();
    drop(g);
}

thread_local! {
    static LOCAL: Mutex<()> = const { Mutex::new(()) };
}

pub fn thread_local_lock() {
    LOCAL.with(|m| drop(m.lock().unwrap()));
}

pub fn branch() {
    match A.lock() {
        Ok(g) => drop(g),
        Err(_) => {}
    }
}

pub fn looping() {
    loop {
        let g = A.lock().unwrap();
        drop(g);
    }
}

fn helper() {}

pub fn held_across_call() {
    let g = A.lock().unwrap();
    helper();
    drop(g);
}
