use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use super::*;
use crate::continuation::sequence as heap_seq;
use hce::{FlagCancellation, NeverCancelled, WorkBudget, WorkResource};
use minerva::metis::{Dot, DotSet, Vouched};
use proptest::prelude::*;
use vav::{assignment, boolean, record, surface};

const ROOM: Limits = Limits {
    prefix: 32,
    trace: 128,
};
const MAX_ID_BYTES: usize = 8192;
const SURFACE_OK: &str = "fn run(input: ::vav::owned::Owner, seed: ::core::primitive::bool, flip: ::core::primitive::bool) -> ::vav::owned::Owner { let w = input.append(seed); let x = w.append(w.cursor_is_odd() && flip); let y = x.append(if x.cursor_is_odd() { seed } else { !seed }); let z = y.append({ let odd = y.cursor_is_odd(); match [if is_first() { odd } else { flip }; if odd { 3 } else { 0 }] { [] => false, [first, .., last] => first && !last } }); z }";

struct BoomOnDrop;
impl Drop for BoomOnDrop {
    fn drop(&mut self) {
        panic!("payload drop boom");
    }
}
struct CancelOnPoll(usize, AtomicUsize, bool);
impl CancellationToken for CancelOnPoll {
    fn is_cancelled(&self) -> bool {
        let hit = self.1.fetch_add(1, Ordering::Relaxed) + 1;
        if self.2 && hit == self.0 {
            std::panic::panic_any(BoomOnDrop);
        }
        !self.2 && hit >= self.0
    }
}

type H = desc::Handle;
type CT<'a> = &'a dyn CancellationToken;
struct Env {
    store: desc::Store,
    bank: IslandBank,
    meter: WorkMeter,
}
macro_rules! m {
    ($(fn $n:ident $(<$l:lifetime>)? (&mut $s:ident $(, $a:ident : $t:ty)*) -> $r:ty = $b:expr;)*) => {
        $(fn $n $(<$l>)? (&mut $s $(, $a: $t)*) -> $r { $b })*
    };
}
impl Env {
    fn new() -> Self {
        Self::with_bank(IslandBank::try_for_limits(ROOM).unwrap())
    }
    fn with_bank(bank: IslandBank) -> Self {
        Self {
            store: desc::Store::new().unwrap(),
            bank,
            meter: WorkMeter::new(WorkBudget::UNBOUNDED),
        }
    }
    fn plen(&self, h: H) -> usize {
        self.store.view(h).unwrap().prefix.len()
    }
    m! {
        fn reprime(&mut self) -> () = self.bank.reprime(ROOM).unwrap();
        fn alloc(&mut self, n: u64) -> H = self.store.allocate(n);
        fn append_bits(&mut self, n: u64, bits: &[bool]) -> H = { let mut h = self.store.allocate(n); for &b in bits { h = self.store.run(&primitive(owned::Operation::Append, b), h, &[]).unwrap().1.unwrap(); } h };
        fn start_l<'p>(&mut self, p: &'p Plan, h: H, l: Limits) -> Outcome<'p> = { let (s, bk, m) = (&mut self.store, &mut self.bank, &mut self.meter); p.start(s, bk, h, l, m, &NeverCancelled).unwrap() };
        fn start<'p>(&mut self, p: &'p Plan, h: H) -> Outcome<'p> = self.start_c(p, h, &NeverCancelled);
        fn start_c<'p>(&mut self, p: &'p Plan, h: H, c: CT<'_>) -> Outcome<'p> = { let (s, bk, m) = (&mut self.store, &mut self.bank, &mut self.meter); p.start(s, bk, h, ROOM, m, c).unwrap() };
        fn try_buf<'p>(&mut self, p: &'p Plan, h: H, c: CT<'_>, b: SummaryBuffer) -> Result<Outcome<'p>, BufferStartFailure<'p>> = { let (s, bk, m) = (&mut self.store, &mut self.bank, &mut self.meter); p.start_with_buffer(s, bk, h, ROOM, m, c, b) };
        fn try_b<'p>(&mut self, p: &'p Plan, h: H, b: SummaryBuffer) -> Result<Outcome<'p>, BufferStartFailure<'p>> = self.try_buf(p, h, &NeverCancelled, b);
        fn b_err<'p>(&mut self, p: &'p Plan, h: H, b: SummaryBuffer) -> BufferStartFailure<'p> = self.try_b(p, h, b).err().unwrap();
        fn resume<'p>(&mut self, r: Residual<'p>) -> Outcome<'p> = self.resume_c(r, &NeverCancelled);
        fn resume_c<'p>(&mut self, r: Residual<'p>, c: CT<'_>) -> Outcome<'p> = r.resume(&mut self.store, &mut self.bank, ROOM, &mut self.meter, c);
        fn resume_with<'p>(&mut self, r: Residual<'p>, b: &mut IslandBank) -> Outcome<'p> = r.resume(&mut self.store, b, ROOM, &mut self.meter, &NeverCancelled);
    }
}
macro_rules! h {
    ($($vis:vis fn $n:ident $(<$l:lifetime>)? ($($a:ident : $t:ty),*) -> $r:ty = $b:expr;)*) => {
        $($vis fn $n $(<$l>)? ($($a: $t),*) -> $r { $b })*
    };
}
h! {
    fn cancel_on(n: usize) -> CancelOnPoll = CancelOnPoll(n, AtomicUsize::new(0), false);
    fn panic_on(n: usize) -> CancelOnPoll = CancelOnPoll(n, AtomicUsize::new(0), true);
    fn lim(prefix: usize, trace: usize) -> Limits = Limits { prefix, trace };
    fn wk(read_words: u64, rounds: u64, actions: u64) -> WorkUsage = WorkUsage { read_words, rounds, actions };
    fn append_plan() -> Plan = append_seq(1, 0);
    fn append_seq(n: usize, len: usize) -> Plan = Plan::new(make_captured(&vec![owned::Operation::Append; n], owned::Pure::Constant(true), vec![], len)).unwrap();
    fn surface_plan(seed: bool, flip: bool) -> Plan = Plan::new(surface::Sequence::parse(SURFACE_OK.parse().unwrap()).unwrap().admit(4).unwrap().capture(vec![seed, flip]).unwrap()).unwrap();
    fn bfn(arity: usize, body: &str) -> boolean::Program = boolean::Program::parse(format!("fn value({}) -> ::core::primitive::bool {{ {body} }}", (0..arity).map(|i| format!("p{i}: ::core::primitive::bool")).collect::<Vec<_>>().join(", ")).parse().unwrap()).unwrap();
    fn quot(arity: usize, body: &str) -> boolean::Quotation = { let t = bfn(arity, body).lower(); let bytes = t.agda().unwrap().as_str().as_bytes().to_vec(); boolean::Quotation::new(t, bytes).unwrap() };
    fn depleted(l: Limits) -> Bank = { let (mut b, mut s) = (try_bank_for_limits(l).unwrap(), desc::Store::new().unwrap()); let h = s.allocate(2); drop(b.prepare(&mut s, &primitive(owned::Operation::Append, false), h, &[], l).unwrap()); b };
    fn make_captured_body(ops: &[owned::Operation], first: owned::Pure, caps: Vec<bool>, len: usize, body_expr: &str, cons_expr: &str) -> source::Captured = { let k = caps.len() + 1; let tails = ops[1..].iter().map(|&op| { let a = assignment::Quotation::new(quot(k, "p0"), assignment::Lengths { when_false: 0, when_true: len }).unwrap(); let b = record::Body::value(bfn(k, body_expr)).unwrap(); let c = record::continuation::Continuation::new(false, quot(2, cons_expr)).unwrap(); source::Tail::new(op, record::Program::new(a, b).unwrap(), c) }).collect(); source::Program::admit(source::Source { parameters: caps.len() as u8, first: source::First { operation: ops[0], argument: first }, tails }, ops.len()).unwrap().capture(caps).unwrap() };
    fn make_captured(ops: &[owned::Operation], first: owned::Pure, caps: Vec<bool>, len: usize) -> source::Captured = make_captured_body(ops, first, caps, len, "p0", "p0 && p1");
    fn body_plan(ops: &[owned::Operation], caps: Vec<bool>, len: usize, b: &str, c: &str) -> Plan = Plan::new(make_captured_body(ops, owned::Pure::Constant(true), caps, len, b, c)).unwrap();
    fn bank_lim(p: usize, t: usize) -> Bank = try_bank_for_limits(lim(p, t)).unwrap();
    fn pid(p: &Plan) -> CanonicalId = p.canonical_id(MAX_ID_BYTES).unwrap();
    fn pub_id(p: &Publication<'_>) -> CanonicalId = p.canonical_id(MAX_ID_BYTES).unwrap();
    fn has_dot(sea: &PublicationSea, d: &PublishedDelta) -> bool = sea.dots_for(d.publication_id()).is_some_and(|ds| ds.contains(d.dot()));
    fn is_cap(r: &PauseReason) -> bool = matches!(r, PauseReason::Limits(PrepareError::Storage(bank::Error::Capacity { .. })));
    fn is_pref(r: &PauseReason) -> bool = matches!(r, PauseReason::Limits(PrepareError::PrefixLimit));
    fn is_snap(r: &RefusalReason, req: usize, av: usize) -> bool = matches!(r, RefusalReason::SnapshotCapacity { required, available } if (*required, *available) == (req, av));
    fn is_unavail(r: &RefusalReason) -> bool = matches!(r, RefusalReason::Preparation(PrepareError::Storage(bank::Error::Unavailable)));
    fn is_foreign(r: &RefusalReason) -> bool = matches!(r, RefusalReason::Preparation(PrepareError::Refused(desc::Refusal::Foreign)));
    fn cert<'p>(o: Outcome<'p>) -> Publication<'p> = match o.verdict { Verdict::Certified(p) => p, _ => panic!("Certified") };
    fn pause_full<'p>(o: Outcome<'p>) -> Pause<'p> = match o.verdict { Verdict::Inconclusive(p) => p, _ => panic!("Pause") };
    fn paused<'p>(o: Outcome<'p>) -> (PauseReason, Residual<'p>) = { let p = pause_full(o); (p.reason, p.residual) };
    fn refused<'p>(o: Outcome<'p>) -> (RefusalReason, Residual<'p>) = match o.verdict { Verdict::Refused(IslandRefusal { reason, residual }) => (reason, residual), _ => panic!("Refusal") };
    fn budget_err<'p>(o: Outcome<'p>) -> (BudgetExceeded, Residual<'p>) = match refused(o) { (RefusalReason::Budget(e), r) => (e, r), _ => panic!("Budget") };
    fn be(e: BudgetExceeded) -> (WorkResource, u64, u64) = (e.resource, e.requested, e.remaining);
    fn mtr(r: u64, rd: u64, a: u64) -> WorkMeter = WorkMeter::new(WorkBudget::new(r, rd, a));
    fn rw(p: &Plan, s: usize, st: &desc::Store, h: H) -> u64 = p.stage_work_for(s, st, h).unwrap().read_words;
    fn pw_id(p: &Publication<'_>) -> CanonicalId = p.passage_witness(MAX_ID_BYTES).unwrap().publication_id().clone();
    fn is_pre_c(r: &PauseReason) -> bool = matches!(r, PauseReason::CancelledBeforePrepare);
    fn is_com_c(r: &PauseReason) -> bool = matches!(r, PauseReason::CancelledBeforeCommit);
    fn sbuf(n: usize, p: usize) -> SummaryBuffer = SummaryBuffer::try_new_with_prefix(n, p).unwrap();
    fn pub_to(p: &Publication<'_>, s: &mut PublicationSea) -> PublishedDelta = p.publish_to(s, MAX_ID_BYTES).unwrap();
    fn run_cert<'p>(p: &'p Plan, allow: u64) -> Publication<'p> = { let mut e = Env::new(); let h = e.alloc(allow); cert(e.start(p, h)) };
}
fn zero_alloc<T>(f: impl FnOnce() -> T) -> T {
    let mut slot = None;
    let info = allocation_counter::measure(|| slot = Some(f()));
    assert_eq!(info.count_total, 0);
    slot.expect("closure executed")
}
#[test]
fn multi_stage_bank_execution_and_reuse_allocate_zero_heap() {
    let (plan, mut env) = (surface_plan(true, false), Env::new());
    let [o1, o2, o3] = [0; 3].map(|_| env.alloc(8));
    let e = env.b_err(&plan, o1, sbuf(2, 0));
    assert_eq!(
        (
            e.required,
            e.available,
            e.required_prefix,
            e.available_prefix
        ),
        (4, 2, 0, 0)
    );
    assert!(env.meter.used() == WorkUsage::ZERO && env.plen(o1) == 0);
    let b1 = sbuf(4, 0);
    let out1 = zero_alloc(|| env.try_b(&plan, o1, b1).unwrap());
    let (u1, pub1) = (out1.usage, cert(out1));
    assert_eq!((pub1.summaries().len(), pub1.final_cursor()), (4, 4));
    assert!(u1 == wk(77, 3, 4) && pub1.billed() == u1);
    let b2 = pub1.into_summary_buffer();
    let (r_cap, res2) = paused(env.try_b(&plan, o2, b2).unwrap());
    assert!(is_cap(&r_cap));
    env.reprime();
    let rec = cert(zero_alloc(|| env.resume(res2))).into_summary_buffer();
    env.reprime();
    let out3 = zero_alloc(|| env.try_b(&plan, o3, rec).unwrap());
    assert!(out3.verdict.is_settled() && out3.usage.read_words == u1.read_words + 32);
}
#[test]
fn work_and_read_word_budgets_refuse_atomically_and_scale_with_history_and_tails() {
    use WorkResource as R;
    let (plan, mut env) = (append_plan(), Env::new());
    let h = env.append_bits(32, &[false; 10]);
    let exp = plan.stage_work_for(0, &env.store, h).unwrap();
    assert_eq!(exp, wk(55, 0, 1));
    env.meter = mtr(45, 10, 10);
    let (e, res) = budget_err(env.start(&plan, h));
    assert!(
        env.meter.used() == WorkUsage::ZERO && env.plen(h) == 10 && res.snapshot_capacity() == 0
    );
    assert_eq!(be(e), (R::ReadWords, 55, 45));
    env.meter = mtr(54, 10, 10);
    let (e2, mut res) = budget_err(env.resume(res));
    assert_eq!(
        (be(e2), res.snapshot_capacity()),
        ((R::ReadWords, 55, 54), 0)
    );
    env.meter = mtr(55, 0, 1);
    res.reserve_snapshot(&env.store, ROOM).unwrap();
    let _ = cert(env.resume(res));
    assert_eq!(env.meter.used(), exp);
    let ops = [owned::Operation::Append; 2];
    let lit = body_plan(&ops, vec![], 0, "false", "false");
    let rich = body_plan(&ops, vec![true], 2, "p0 && p1", "p0 && p1");
    let (h_lit, h_rich) = (env.alloc(4), env.alloc(4));
    let wl = rw(&lit, 0, &env.store, h_lit);
    let wr = rw(&rich, 0, &env.store, h_rich);
    env.meter = mtr(wl, 1, 1);
    let (eb, _) = budget_err(env.start(&rich, h_rich));
    assert!(wr > wl && (be(eb), env.plen(h_rich)) == ((R::ReadWords, wr, wl), 0));
    env.meter = mtr(wl, 1, 1);
    let (_, r_lit) = budget_err(env.start(&lit, h_lit));
    assert_eq!((r_lit.stage(), env.plen(r_lit.attempted())), (1, 1));
    let (sp, mut env2) = (surface_plan(false, true), Env::new());
    let owner = env2.alloc(8);
    env2.meter = mtr(100, 0, 10);
    let out = env2.start(&sp, owner);
    assert!(out.usage == WorkUsage::ZERO && env2.meter.used() == WorkUsage::ZERO);
    let (e, res) = budget_err(out);
    assert!(be(e) == (R::Rounds, 1, 0) && res.stage() == 0 && env2.plen(owner) == 0);
    env2.meter = mtr(100, 10, 2);
    let (e, res2) = budget_err(env2.resume(res));
    assert!(e.resource == R::Actions && res2.stage() == 2 && res2.summaries().len() == 2);
    assert_eq!(env2.plen(res2.attempted()), 2);
    env2.meter = WorkMeter::new(WorkBudget::UNBOUNDED);
    let ok = cert(env2.resume(res2));
    assert_eq!((ok.final_cursor(), ok.billed()), (4, wk(77, 3, 4)));
    // Zero-round budget permits terminal stages (fault or exhausted allowance) even with an unreachable tail.
    let fault_tail = body_plan(
        &[owned::Operation::FaultAfterAppend, owned::Operation::Append],
        vec![],
        2,
        "p0",
        "p0 && p1",
    );
    let mut env3 = Env::new();
    let hf = env3.alloc(4);
    env3.meter = mtr(100, 0, 1);
    let out_f = env3.start(&fault_tail, hf);
    assert!(matches!(out_f.verdict, Verdict::Refuted(ref s) if s.kind() == StopKind::Fault));
    assert_eq!(out_f.usage.rounds, 0);
    env3.reprime();
    let ha = env3.alloc(0);
    env3.meter = mtr(100, 0, 1);
    let out_a = env3.start(&lit, ha);
    assert!(matches!(
        out_a.verdict,
        Verdict::Refuted(ref s) if matches!(s.kind(), StopKind::DomainRefusal { .. })
    ));
    assert_eq!(out_a.usage.rounds, 0);
}
#[test]
fn cancellation_before_prepare_and_before_commit_preserve_store_bank_and_retry_invariant_key() {
    let (plan, mut env) = (surface_plan(true, true), Env::new());
    let (owner, buf) = (env.alloc(8), sbuf(plan.invocations(), 0));
    let flag = AtomicBool::new(true);
    let fc = FlagCancellation::new(&flag);
    let out_pre = zero_alloc(|| env.try_buf(&plan, owner, &fc, buf).unwrap());
    assert!(out_pre.usage == WorkUsage::ZERO && env.meter.used() == WorkUsage::ZERO);
    let (r, res) = paused(out_pre);
    assert!(is_pre_c(&r) && res.stage() == 0 && env.plen(owner) == 0);
    let out_mid = zero_alloc(|| env.resume_c(res, &cancel_on(4)));
    let (mid_u, (r2, res2)) = (out_mid.usage, paused(out_mid));
    let s1_rw = rw(&plan, 1, &env.store, res2.attempted());
    assert!(is_com_c(&r2) && res2.stage() == 1 && res2.summaries().len() == 1);
    assert!(env.plen(res2.attempted()) == 1 && mid_u == wk(31, 2, 2));
    assert_eq!(env.meter.used(), wk(31, 2, 2));
    let rp = cert(zero_alloc(|| env.resume(res2)));
    let exp = wk(77 + s1_rw, 4, 5);
    assert!(rp.final_cursor() == 4 && rp.billed() == exp && env.meter.used() == exp);
    let clean = run_cert(&plan, 8);
    assert!(rp.billed() != clean.billed() && pub_id(&rp) == pub_id(&clean));
    let (mut sa, mut sb) = (PublicationSea::new(1), PublicationSea::new(2));
    let (da, db) = (pub_to(&rp, &mut sa), pub_to(&clean, &mut sb));
    sa.absorb(Vouched::trust(2, &db)).unwrap();
    sb.absorb(Vouched::trust(1, &da)).unwrap();
    assert!(sa.len() == 1 && sa.entries_eq(&sb));
}
#[test]
fn standby_backings_depleted_probes_and_panicking_cancel_poll_preserve_state() {
    let plan = append_plan();
    let mut e1 = Env::with_bank(IslandBank::from_pair(bank_lim(4, 16), bank_lim(1, 2)));
    let (b1, s1) = (e1.append_bits(32, &[false; 8]), e1.alloc(8));
    assert!(is_cap(&paused(e1.start(&plan, b1)).0));
    let _ = cert(e1.start(&plan, s1));
    let mut e2 = Env::with_bank(IslandBank::from_pair(bank_lim(4, 16), bank_lim(16, 32)));
    let (b2, s2) = (e2.append_bits(32, &[false; 8]), e2.alloc(8));
    let (rc, res) = paused(e2.start_c(&plan, b2, &cancel_on(2)));
    assert!(matches!(rc, PauseReason::CancelledBeforeCommit));
    let _ = (
        cert(e2.start(&plan, s2)),
        cert(zero_alloc(|| e2.resume(res))),
    );
    let (mut env, mut foreign) = (Env::new(), desc::Store::new().unwrap());
    let (big, fh) = (env.append_bits(32, &[false; 8]), foreign.allocate(4));
    let mut dp = IslandBank::from_pair(depleted(lim(16, 32)), bank_lim(16, 32));
    let mut ref_of = |b: &mut IslandBank, h| {
        let (s, m) = (&mut env.store, &mut env.meter);
        refused(plan.start(s, b, h, ROOM, m, &NeverCancelled).unwrap()).0
    };
    assert!(is_foreign(&ref_of(&mut dp, fh)) && is_unavail(&ref_of(&mut dp, big)));
    assert!(is_foreign(&ref_of(&mut dp, fh)));
    let mut mixed = IslandBank::from_pair(bank_lim(4, 16), depleted(lim(16, 32)));
    assert!(is_unavail(&ref_of(&mut mixed, big)));
    assert!(matches!(
        mixed.reprime(ROOM),
        Err(ReprimeError::Unavailable)
    ));
    let (multi, owner) = (surface_plan(true, false), env.alloc(8));
    let (r1, res1) = paused(env.start_c(&multi, owner, &panic_on(3)));
    assert!(matches!(r1, PauseReason::CancelCallbackPanicked));
    assert_eq!((res1.stage(), env.plen(res1.attempted())), (1, 1));
    let (r2, res2) = paused(env.resume_c(res1, &panic_on(2)));
    assert!(matches!(r2, PauseReason::CancelCallbackPanicked));
    assert_eq!((res2.stage(), env.plen(res2.attempted())), (1, 1));
    assert_eq!(cert(zero_alloc(|| env.resume(res2))).final_cursor(), 4);
    env.bank.reprime(ROOM).unwrap();
    let o2 = env.alloc(8);
    let (rl, res) = paused(env.start_l(&multi, o2, lim(1, 128)));
    assert!(is_pref(&rl) && res.stage() == 1);
    let mut small = IslandBank::try_for_limits(lim(1, 1)).unwrap();
    let (rcap, res) = paused(env.resume_with(res, &mut small));
    assert!(is_cap(&rcap));
    std::mem::swap(&mut env.store, &mut foreign);
    let (rf, res) = refused(env.resume(res));
    std::mem::swap(&mut env.store, &mut foreign);
    assert!(is_foreign(&rf));
    let mut empty = IslandBank::from_single(depleted(lim(4, 8)));
    let (ru, res) = refused(env.resume_with(res, &mut empty));
    assert!(is_unavail(&ru) && matches!(empty.reprime(ROOM), Err(ReprimeError::Unavailable)));
    assert_eq!(cert(env.resume(res)).final_cursor(), 4);
}
#[test]
fn canonical_ids_publication_sea_convergence_passage_and_conflict_refusal() {
    let (pl_a, pl_b) = (surface_plan(true, false), surface_plan(false, true));
    let (id_a, fid) = (
        pid(&pl_a),
        pl_a.fixed_canonical_id::<MAX_ID_BYTES>().unwrap(),
    );
    assert!(id_a.as_bytes() == fid.as_bytes() && id_a != pid(&pl_b));
    let (pa, pb) = (run_cert(&pl_a, 8), run_cert(&pl_b, 8));
    assert!(pub_id(&pa) == pub_id(&run_cert(&pl_a, 8)) && pub_id(&pa) != pub_id(&pb));
    let ops = [owned::Operation::Append; 2];
    for n in [2, 0] {
        let bt = body_plan(&ops, vec![], n, "true", "false");
        let bf = body_plan(&ops, vec![], n, "false", "false");
        assert!(pid(&bt) != pid(&bf) && pub_id(&run_cert(&bt, 4)) != pub_id(&run_cert(&bf, 4)));
    }
    let mut ex = PublicationSea::new(7);
    let _ = ex.context.insert(Dot::new(7, std::num::NonZeroU64::MAX));
    let before = ex.context().clone();
    assert!(ex.publish(&pa, MAX_ID_BYTES) == Err(PublishError::CounterExhausted { station: 7 }));
    assert!(ex.is_empty() && ex.context() == &before);
    let (mut wa, mut wb) = (PublicationSea::new(7), PublicationSea::new(7));
    let (da, db) = (pub_to(&pa, &mut wa), pub_to(&pb, &mut wb));
    assert!(da.dot() == db.dot() && da.publication_id() != db.publication_id());
    assert_eq!(wa.absorb(Vouched::trust(7, &da)), Ok(()));
    assert_eq!(
        wa.absorb(Vouched::trust(7, &db)),
        Err(AbsorbError::DotConflict { dot: db.dot() })
    );
    assert!(wa.len() == 1 && has_dot(&wa, &da) && !wa.contains(db.publication_id()));
    let mut recv = PublicationSea::new(99);
    let mm = AbsorbError::StationMismatch {
        vouched: 99,
        dot: db.dot(),
    };
    assert!(recv.absorb(Vouched::trust(99, &db)) == Err(mm) && recv.is_empty());
    assert_eq!(recv.context(), &DotSet::new());
    let pl_c = append_seq(3, 2);
    let pc = run_cert(&pl_c, 4);
    let w = pc.passage_witness(MAX_ID_BYTES).unwrap();
    assert!(w.final_cursor_is_odd());
    let pl_d = surface_plan(w.final_cursor_is_odd(), true);
    let pd = run_cert(&pl_d, 4);
    let (mut r1, mut r2) = (PublicationSea::new(1), PublicationSea::new(2));
    let (dc, dd) = (pub_to(&pc, &mut r1), pub_to(&pd, &mut r2));
    assert!(
        dc.publication_id() == w.publication_id() && dc.publication_id() != dd.publication_id()
    );
    r1.absorb(Vouched::trust(2, &dd)).unwrap();
    r2.absorb(Vouched::trust(1, &dc)).unwrap();
    assert!(r1.entries_eq(&r2) && has_dot(&r1, &dc) && has_dot(&r1, &dd));
}
#[test]
fn publication_id_binds_starting_snapshot_and_survives_pause_resume() {
    let (plan, mut env, mut foreign) = (append_seq(2, 2), Env::new(), desc::Store::new().unwrap());
    let (of, ot) = (env.append_bits(8, &[false]), env.append_bits(8, &[true]));
    let olow = env.append_bits(7, &[false]);
    let (opaused, oforeign) = (env.append_bits(8, &[false]), env.append_bits(8, &[false]));
    let pf = cert(env.start(&plan, of));
    env.reprime();
    let pt = cert(env.start(&plan, ot));
    env.reprime();
    let plow = cert(env.start(&plan, olow));
    assert_eq!((pf.final_cursor(), pt.final_cursor()), (3, 3));
    assert_eq!((pf.initial_allowance(), pf.initial_epoch()), (7, 1));
    assert!(pf.initial_prefix() == [false] && pt.initial_prefix() == [true]);
    assert!(pub_id(&pf) != pub_id(&pt) && pub_id(&pf) != pub_id(&plow));
    assert_ne!(pw_id(&pf), pw_id(&pt));
    let mut sea = PublicationSea::new(1);
    let _ = (pub_to(&pf, &mut sea), pub_to(&pt, &mut sea));
    assert_eq!(sea.len(), 2);
    let before = env.meter.used();
    let e = env.b_err(&plan, opaused, sbuf(2, 0));
    assert!((e.required_prefix, e.available_prefix) == (1, 0) && env.meter.used() == before);
    std::mem::swap(&mut env.store, &mut foreign);
    let (_, fres) = refused(env.try_b(&plan, oforeign, e.buffer).unwrap());
    std::mem::swap(&mut env.store, &mut foreign);
    assert!(is_snap(&refused(zero_alloc(|| env.resume(fres))).0, 1, 0));
    env.reprime();
    let b1 = sbuf(2, 1);
    let (_, res0) = paused(zero_alloc(|| {
        env.try_buf(&plan, opaused, &cancel_on(2), b1).unwrap()
    }));
    let (_, res1) = paused(zero_alloc(|| env.resume_c(res0, &cancel_on(4))));
    assert!(res1.stage() == 1 && pub_id(&cert(zero_alloc(|| env.resume(res1)))) == pub_id(&pf));
    let [h_lim, h_ref, h_can] = [0; 3].map(|_| env.append_bits(32, &[true; 10]));
    let m0 = env.meter.used();
    let p_lim = pause_full(env.start_l(&plan, h_lim, lim(4, 128)));
    assert!(is_pref(&p_lim.reason) && env.meter.used() == m0);
    assert!(p_lim.snapshot_required == 10 && p_lim.needs_snapshot());
    let (r_sc, mut res_lim) = refused(zero_alloc(|| env.resume(p_lim.residual)));
    assert!(is_snap(&r_sc, 10, 0));
    res_lim.reserve_snapshot(&env.store, ROOM).unwrap();
    env.reprime();
    let p_raised = cert(zero_alloc(|| env.resume(res_lim)));
    env.reprime();
    let p_ref = cert(env.start(&plan, h_ref));
    assert!(p_raised.initial_prefix() == [true; 10] && pub_id(&p_raised) == pub_id(&p_ref));
    let flag = AtomicBool::new(true);
    let fc = FlagCancellation::new(&flag);
    let mut p_can = pause_full(env.start_c(&plan, h_can, &fc));
    assert!(is_pre_c(&p_can.reason) && p_can.snapshot_required == 10 && p_can.needs_snapshot());
    flag.store(false, Ordering::Relaxed);
    p_can.residual.reserve_snapshot(&env.store, ROOM).unwrap();
    assert!(!p_can.needs_snapshot());
    env.reprime();
    let p_ret = cert(zero_alloc(|| env.resume_c(p_can.residual, &fc)));
    assert_eq!(pub_id(&p_ret), pub_id(&p_ref));
}
proptest! {
    #[test]
    fn island_agrees_exactly_with_heap_sequence_executor(
        ops in proptest::collection::vec(prop_oneof![Just(owned::Operation::Append), Just(owned::Operation::RefuseAfterAppend), Just(owned::Operation::FaultAfterAppend)], 1..=6),
        first_bit in any::<bool>(), caps in proptest::collection::vec(any::<bool>(), 0..=3), len in 0usize..=4, allow in 0u64..=8,
    ) {
        let iplan = Plan::new(make_captured(&ops, owned::Pure::Constant(first_bit), caps.clone(), len)).unwrap();
        let hplan = heap_seq::Prepared::new(make_captured(&ops, owned::Pure::Constant(first_bit), caps, len)).unwrap();
        let (mut env, mut sh) = (Env::new(), desc::Store::new().unwrap());
        let (oi, oh) = (env.alloc(allow), sh.allocate(allow));
        let out_i = env.start(&iplan, oi);
        let heap_seq::Progress::Stopped(eh) = hplan.start(&mut sh, oh, ROOM).unwrap() else { panic!("ROOM") };
        match (out_i.verdict, eh.stop()) {
            (Verdict::Certified(pi), heap_seq::Stop::Completed) => {
                let hp = &sh.view(eh.owner().unwrap()).unwrap().prefix;
                prop_assert_eq!((pi.summaries().len(), pi.final_cursor()), (eh.receipt_count(), hp.len()));
                prop_assert_eq!(&env.store.view(pi.final_owner()).unwrap().prefix, hp);
                prop_assert_eq!((out_i.usage.actions, out_i.usage.rounds), (ops.len() as u64, (ops.len() - 1) as u64));
                prop_assert!(out_i.usage.read_words >= ops.len() as u64);
            }
            (Verdict::Refuted(si), heap_seq::Stop::Refused) => {
                let hp = &sh.view(eh.owner().unwrap()).unwrap().prefix;
                prop_assert_eq!((si.stage(), si.summaries().len()), (eh.stage(), eh.receipt_count()));
                let StopKind::DomainRefusal { owner, cursor } = si.kind() else { panic!("DomainRefusal") };
                prop_assert_eq!((cursor, &env.store.view(owner).unwrap().prefix), (hp.len(), hp));
            }
            (Verdict::Refuted(si), heap_seq::Stop::Faulted) => {
                prop_assert_eq!((si.stage(), si.summaries().len(), si.kind(), si.owner()), (eh.stage(), eh.receipt_count(), StopKind::Fault, None));
            }
            (o, s) => panic!("mismatch: {:?} vs {s:?}", o.is_settled()),
        }
    }
}
