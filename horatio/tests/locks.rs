//! Static mutex skeleton reading over synthetic ULLBC.

use horatio::{
    LlbcDocument,
    control::locks::{self, Error, Origin, Reason},
};
use proptest::prelude::*;
use serde_json::{Value, json};

// Global slots: three local statics, then the refused shapes.
const A: usize = 0;
const B: usize = 1;
const FOREIGN: usize = 3;
const CONSTANT: usize = 4;
const PLAIN: usize = 5;
const THREAD_LOCAL: usize = 6;

// Function slots of the modeled callees, after the entry functions.
const LOCK: usize = 0;
const UNWRAP: usize = 1;
const EXPECT: usize = 2;
const MEM_DROP: usize = 3;
const MEM_FORGET: usize = 4;
const GLUE: usize = 5;
const HELPER: usize = 6;

type Receiver = Box<dyn Fn(&mut Body) -> usize>;
type EscapeStep = Box<dyn Fn(&mut Body, usize)>;
type Emitted = (usize, Vec<Value>);
type Expected = Vec<(String, u64)>;

fn name(path: &[&str]) -> Value {
    json!(
        path.iter()
            .map(|s| json!({"Ident":[s,0]}))
            .collect::<Vec<_>>()
    )
}
fn generics(types: Vec<Value>) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}
fn adt(id: usize, types: Vec<Value>) -> Value {
    json!({"Adt":{"id":{"Adt":id},"generics":generics(types)}})
}
fn unit() -> Value {
    json!({"Adt":{"id":"Tuple","generics":generics(vec![])}})
}
fn mutex() -> Value {
    adt(0, vec![unit()])
}
fn guard() -> Value {
    adt(1, vec![unit()])
}
fn local(i: usize) -> Value {
    json!({"kind":{"Local":i},"ty":null})
}
fn deref(base: Value) -> Value {
    json!({"kind":{"Projection":[base,"Deref"]},"ty":null})
}
fn global(id: usize) -> Value {
    json!({"kind":{"Global":{"id":id,"generics":generics(vec![])}},"ty":null})
}
fn moved(place: Value) -> Value {
    json!({"Move":place})
}
fn assign(to: usize, value: Value) -> Value {
    json!({"kind":{"Assign":[local(to),value]}})
}
fn borrow(to: usize, place: Value) -> Value {
    assign(to, json!({"Ref":{"place":place,"kind":"Shared"}}))
}
fn transfer(to: usize, from: usize) -> Value {
    assign(to, json!({"Use":[moved(local(from)),"Yes"]}))
}
fn pointer(id: usize) -> Value {
    json!({"kind":{"Fun":{"Regular":id}},"generics":generics(vec![])})
}
fn span(line: usize) -> Value {
    json!({"data":{"file_id":0,"beg":{"line":line,"col":4},"end":{"line":line,"col":9}}})
}

/// Builds the body of one entry function, block by block.
struct Body {
    offset: usize,
    locals: usize,
    blocks: Vec<Value>,
    pending: Vec<Value>,
}

impl Body {
    fn new(offset: usize) -> Self {
        Self {
            offset,
            locals: 1,
            blocks: vec![],
            pending: vec![],
        }
    }
    fn fresh(&mut self) -> usize {
        self.locals += 1;
        self.locals - 1
    }
    fn statement(&mut self, statement: Value) {
        self.pending.push(statement);
    }
    fn end(&mut self, kind: Value) {
        let line = self.blocks.len() + 1;
        let statements = std::mem::take(&mut self.pending);
        self.blocks
            .push(json!({"statements":statements,"terminator":{"kind":kind,"span":span(line)}}));
    }
    // The cleanup block follows the normal blocks; `finish` appends it.
    fn call(&mut self, callee: usize, args: Vec<Value>, dest: usize) {
        let target = self.blocks.len() + 1;
        self.end(
            json!({"Call":{"call":{"func":{"Regular":pointer(self.offset + callee)},
            "args":args,"dest":local(dest)},"target":target,"on_unwind":usize::MAX}}),
        );
    }
    fn release(&mut self, guard: usize) {
        let target = self.blocks.len() + 1;
        self.end(json!({"Drop":{"kind":"Precise","place":local(guard),
            "fn_ptr":pointer(self.offset + GLUE),"target":target,"on_unwind":usize::MAX}}));
    }
    /// `let g = S.lock().unwrap();` in the pinned shape; returns the guard local.
    fn acquire(&mut self, static_: usize) -> usize {
        let (reference, carried, receiver, result, guard) = (
            self.fresh(),
            self.fresh(),
            self.fresh(),
            self.fresh(),
            self.fresh(),
        );
        self.statement(borrow(reference, global(static_)));
        self.statement(transfer(carried, reference));
        self.statement(borrow(receiver, deref(local(carried))));
        self.call(LOCK, vec![moved(local(receiver))], result);
        self.call(UNWRAP, vec![moved(local(result))], guard);
        guard
    }
    fn mem(&mut self, callee: usize, guard: usize) {
        let (argument, unit) = (self.fresh(), self.fresh());
        self.statement(transfer(argument, guard));
        self.call(callee, vec![moved(local(argument))], unit);
    }
    fn finish(mut self) -> (usize, Vec<Value>) {
        self.statement(assign(0, json!({"Aggregate":[{"Adt":[{"id":"Tuple","generics":generics(vec![])},null,null]},[]]})));
        self.end(json!("Return"));
        let cleanup = self.blocks.len();
        self.blocks
            .push(json!({"statements":[],"terminator":{"kind":"UnwindResume","span":span(0)}}));
        for block in &mut self.blocks {
            for key in ["Call", "Drop"] {
                if let Some(unwind) =
                    block.pointer_mut(&format!("/terminator/kind/{key}/on_unwind"))
                {
                    *unwind = json!(cleanup);
                }
            }
        }
        (self.locals, self.blocks)
    }
}

fn entry(slot: usize, path: &str, arguments: usize, locals: usize, blocks: Vec<Value>) -> Value {
    json!({"def_id":slot,"item_meta":{"name":name(&["fixture",path]),"is_local":true},
        "generics":{"regions":[],"types":[],"const_generics":[],"trait_clauses":[]},
        "body":{"Unstructured":{"locals":{"arg_count":arguments,
            "locals":(0..locals).map(|i|json!({"index":i,"ty":null})).collect::<Vec<_>>()},
            "body":blocks}}})
}

fn callee(slot: usize, meta: Value) -> Value {
    json!({"def_id":slot,"item_meta":meta,"body":"Opaque"})
}

fn method(owner: Value, prefix: &[&str], method: &str) -> Value {
    let mut parts = name(prefix).as_array().unwrap().clone();
    parts.push(json!({"Impl":{"Ty":{"skip_binder":owner}}}));
    parts.push(json!({"Ident":[method,0]}));
    json!({"is_local":false,"name":parts})
}

fn static_(slot: usize, path: &str, kind: &str, is_local: bool, ty: Value) -> Value {
    json!({"def_id":slot,"item_meta":{"name":name(&["fixture",path]),"is_local":is_local},
        "global_kind":kind,"ty":ty})
}

/// A document with one entry function per body, then the modeled callees.
fn document(bodies: Vec<(usize, Vec<Value>)>) -> Value {
    document_with(bodies, 0)
}

fn document_with(bodies: Vec<(usize, Vec<Value>)>, arguments: usize) -> Value {
    let n = bodies.len();
    let mut functions: Vec<Value> = bodies
        .into_iter()
        .enumerate()
        .map(|(i, (locals, blocks))| entry(i, &format!("t{i}"), arguments, locals, blocks))
        .collect();
    let result = adt(2, vec![guard(), unit()]);
    let mut glue = name(&["std", "sync", "poison", "mutex", "MutexGuard"])
        .as_array()
        .unwrap()
        .clone();
    glue.extend([
        json!({"Impl":{"Trait":0}}),
        json!({"Ident":["drop_glue",0]}),
    ]);
    let metas = [
        method(mutex(), &["std", "sync", "poison", "mutex"], "lock"),
        method(result.clone(), &["core", "result"], "unwrap"),
        method(result, &["core", "result"], "expect"),
        json!({"is_local":false,"name":name(&["core","mem","drop"]),"diagnostic_item":"mem_drop"}),
        json!({"is_local":false,"name":name(&["core","mem","forget"]),"diagnostic_item":"mem_forget"}),
        json!({"is_local":false,"name":glue}),
        json!({"is_local":false,"name":name(&["fixture","helper"])}),
    ];
    for (i, meta) in metas.into_iter().enumerate() {
        functions.push(callee(n + i, meta));
    }
    let foreign = |slot, path: &[&str], kind| json!({"def_id":slot,"item_meta":{"is_local":false,"name":name(path)},"kind":kind});
    json!({"charon_version":"0.1.232","has_errors":false,"translated":{
        "options":{"ullbc":true,"precise_drops":true},
        "files":[{"id":0,"name":{"Local":"fixture.rs"}}],
        "type_decls":[
            foreign(0,&["std","sync","poison","mutex","Mutex"],json!("Opaque")),
            foreign(1,&["std","sync","poison","mutex","MutexGuard"],json!("Opaque")),
            foreign(2,&["core","result","Result"],json!("Opaque"))],
        "global_decls":[
            static_(0,"A","Static",true,mutex()), static_(1,"B","Static",true,mutex()),
            static_(2,"C","Static",true,mutex()), static_(3,"FOREIGN","Static",false,mutex()),
            static_(4,"CONSTANT","NamedConst",true,mutex()), static_(5,"PLAIN","Static",true,unit()),
            static_(6,"THREAD_LOCAL","ThreadLocal",true,mutex())],
        "trait_decls":[{"def_id":0,"item_meta":{"is_local":false,"name":name(&["core","marker","Destruct"])}}],
        "trait_impls":[{"def_id":0,"item_meta":{"is_local":false},"impl_trait":{"id":0,"generics":generics(vec![guard()])}}],
        "fun_decls":functions}})
}

fn read(document: &Value, threads: usize) -> Result<Value, Error> {
    let text = document.to_string();
    let input = LlbcDocument::try_from(text.as_str()).unwrap();
    let paths: Vec<[String; 2]> = (0..threads)
        .map(|i| ["fixture".into(), format!("t{i}")])
        .collect();
    let paths: Vec<Vec<&str>> = paths
        .iter()
        .map(|p| p.iter().map(String::as_str).collect())
        .collect();
    let entries: Vec<&[&str]> = paths.iter().map(Vec::as_slice).collect();
    let skeleton = locks::skeleton(input, &entries)?;
    assert_eq!(skeleton.document().as_str(), text);
    Ok(serde_json::to_value(&skeleton).unwrap())
}

fn one(body: Body) -> Result<Value, Error> {
    read(&document(vec![body.finish()]), 1)
}

fn refused(result: Result<Value, Error>) -> Reason {
    result.expect_err("expected a refusal").reason()
}

fn operations(skeleton: &Value, thread: usize) -> Vec<(String, u64)> {
    skeleton["threads"][thread]["operations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|o| {
            (
                o["op"].as_str().unwrap().to_owned(),
                o["lock"].as_u64().unwrap(),
            )
        })
        .collect()
}

fn ops(items: &[(&str, u64)]) -> Vec<(String, u64)> {
    items
        .iter()
        .map(|(op, lock)| ((*op).to_owned(), *lock))
        .collect()
}

#[test]
fn reads_each_thread_in_order_with_first_acquire_lock_numbering() {
    let mut first = Body::new(2);
    let a = first.acquire(A);
    let b = first.acquire(B);
    first.release(b);
    first.mem(MEM_DROP, a);
    let mut second = Body::new(2);
    let b = second.acquire(B);
    second.mem(MEM_DROP, b);
    let skeleton = read(&document(vec![first.finish(), second.finish()]), 2).unwrap();
    assert_eq!(skeleton["format"], locks::FORMAT);
    assert_eq!(skeleton["version"], locks::VERSION);
    assert_eq!(skeleton["profile"], locks::PROFILE);
    assert_eq!(
        skeleton["locks"],
        json!([{"global":0,"path":["fixture","A"]},{"global":1,"path":["fixture","B"]}])
    );
    assert_eq!(
        operations(&skeleton, 0),
        ops(&[
            ("acquire", 0),
            ("acquire", 1),
            ("release", 1),
            ("release", 0)
        ])
    );
    assert_eq!(
        operations(&skeleton, 1),
        ops(&[("acquire", 1), ("release", 1)])
    );
    assert_eq!(
        skeleton["threads"][0]["operations"][0]["site"],
        json!({"block":0,"file":"fixture.rs","line":1,"column":5})
    );
    assert_eq!(skeleton["threads"][1]["entry"], json!(["fixture", "t1"]));
}

#[test]
fn a_reacquire_is_read_in_full() {
    let mut body = Body::new(1);
    let first = body.acquire(A);
    let second = body.acquire(A);
    body.release(second);
    body.release(first);
    let skeleton = one(body).unwrap();
    assert_eq!(
        operations(&skeleton, 0),
        ops(&[
            ("acquire", 0),
            ("acquire", 0),
            ("release", 0),
            ("release", 0)
        ])
    );
}

#[test]
fn forget_consumes_a_guard_without_a_release() {
    let mut body = Body::new(1);
    let guard = body.acquire(A);
    body.mem(MEM_FORGET, guard);
    assert_eq!(operations(&one(body).unwrap(), 0), ops(&[("acquire", 0)]));
}

#[test]
fn a_guard_moved_between_locals_keeps_its_lock() {
    let mut body = Body::new(1);
    let guard = body.acquire(B);
    let moved_to = body.fresh();
    body.statement(transfer(moved_to, guard));
    body.release(moved_to);
    assert_eq!(
        operations(&one(body).unwrap(), 0),
        ops(&[("acquire", 0), ("release", 0)])
    );
}

#[test]
fn expect_takes_a_message_and_yields_the_guard() {
    let mut body = Body::new(1);
    let (reference, receiver, result, message, guard) = (
        body.fresh(),
        body.fresh(),
        body.fresh(),
        body.fresh(),
        body.fresh(),
    );
    body.statement(borrow(reference, global(A)));
    body.statement(borrow(receiver, deref(local(reference))));
    body.call(LOCK, vec![moved(local(receiver))], result);
    body.statement(assign(
        message,
        json!({"Use":[{"Const":{"kind":{"Literal":{"Str":"a"}}}},"Yes"]}),
    ));
    body.call(
        EXPECT,
        vec![moved(local(result)), moved(local(message))],
        guard,
    );
    body.release(guard);
    assert_eq!(
        operations(&one(body).unwrap(), 0),
        ops(&[("acquire", 0), ("release", 0)])
    );
}

#[test]
fn storage_death_never_releases() {
    let mut body = Body::new(1);
    let guard = body.acquire(A);
    body.statement(json!({"kind":{"StorageDead":guard}}));
    body.release(guard);
    assert_eq!(refused(one(body)), Reason::Drop);
    let mut body = Body::new(1);
    let guard = body.acquire(A);
    body.statement(json!({"kind":{"StorageDead":guard}}));
    assert_eq!(refused(one(body)), Reason::Drop);
    // Storage death of a moved-out guard is allowed.
    let mut body = Body::new(1);
    let guard = body.acquire(A);
    body.mem(MEM_DROP, guard);
    body.statement(json!({"kind":{"StorageDead":guard}}));
    assert_eq!(
        operations(&one(body).unwrap(), 0),
        ops(&[("acquire", 0), ("release", 0)])
    );
}

#[test]
fn every_guard_is_released_or_forgotten() {
    let mut body = Body::new(1);
    body.acquire(A);
    assert_eq!(refused(one(body)), Reason::Drop);
}

#[test]
fn an_unknown_call_is_refused_not_skipped() {
    let mut body = Body::new(1);
    let guard = body.acquire(A);
    let unit = body.fresh();
    body.call(HELPER, vec![], unit);
    body.release(guard);
    let error = one(body).unwrap_err();
    assert_eq!(
        (error.reason(), error.entry(), error.block()),
        (Reason::Callee, Some(0), Some(2))
    );
    // A destructor call outside a drop terminator is refused too.
    let mut body = Body::new(1);
    let guard = body.acquire(A);
    body.call(GLUE, vec![moved(local(guard))], 0);
    assert_eq!(refused(one(body)), Reason::Callee);
}

#[test]
fn each_unidentified_receiver_is_refused_with_its_origin() {
    // `let t = &C; t.lock()`: a borrow of a local value.
    let temporary = |body: &mut Body| {
        let (value, receiver) = (body.fresh(), body.fresh());
        body.statement(assign(
            value,
            json!({"Use":[{"Copy":global(CONSTANT)},"Yes"]}),
        ));
        body.statement(borrow(receiver, local(value)));
        receiver
    };
    // A field below a static.
    let projection = |body: &mut Body| {
        let (reference, receiver) = (body.fresh(), body.fresh());
        body.statement(borrow(reference, global(A)));
        let field = json!({"kind":{"Projection":[deref(local(reference)),{"Field":[{"Adt":[9,null]},0]}]},"ty":null});
        body.statement(borrow(receiver, field));
        receiver
    };
    // A reference loaded through a reference.
    let load = |body: &mut Body| {
        let (reference, loaded, receiver) = (body.fresh(), body.fresh(), body.fresh());
        body.statement(borrow(reference, global(A)));
        body.statement(assign(
            loaded,
            json!({"Use":[{"Copy":deref(local(reference))},"No"]}),
        ));
        body.statement(borrow(receiver, deref(local(loaded))));
        receiver
    };
    let not_static = |target| {
        move |body: &mut Body| {
            let receiver = body.fresh();
            body.statement(borrow(receiver, global(target)));
            receiver
        }
    };
    let never_written = |body: &mut Body| body.fresh();
    let cases: [(Receiver, Reason); 7] = [
        (Box::new(temporary), Reason::Unidentified(Origin::Temporary)),
        (
            Box::new(projection),
            Reason::Unidentified(Origin::Projection),
        ),
        (Box::new(load), Reason::Unidentified(Origin::Load)),
        (
            Box::new(not_static(CONSTANT)),
            Reason::Unidentified(Origin::NotStatic),
        ),
        (
            Box::new(not_static(THREAD_LOCAL)),
            Reason::Unidentified(Origin::NotStatic),
        ),
        (
            Box::new(never_written),
            Reason::Unidentified(Origin::Unknown),
        ),
        (Box::new(not_static(FOREIGN)), Reason::ForeignStatic),
    ];
    for (receiver, reason) in cases {
        let mut body = Body::new(1);
        let receiver = receiver(&mut body);
        let (result, guard) = (body.fresh(), body.fresh());
        body.call(LOCK, vec![moved(local(receiver))], result);
        body.call(UNWRAP, vec![moved(local(result))], guard);
        body.release(guard);
        assert_eq!(refused(one(body)), reason);
    }
}

#[test]
fn a_static_that_is_not_a_mutex_is_refused() {
    let mut body = Body::new(1);
    let guard = body.acquire(PLAIN);
    body.release(guard);
    assert_eq!(refused(one(body)), Reason::Carrier);
}

#[test]
fn guards_that_leave_the_tracked_locals_are_refused() {
    let aggregate = |operand| json!({"Aggregate":[{"Adt":[{"id":"Tuple","generics":generics(vec![])},null,null]},[operand]]});
    let escapes: [EscapeStep; 4] = [
        Box::new(|body, guard| body.statement(transfer(0, guard))),
        Box::new(move |body, guard| {
            let pair = body.fresh();
            body.statement(assign(pair, aggregate(moved(local(guard)))));
        }),
        Box::new(|body, guard| {
            let copy = body.fresh();
            body.statement(assign(copy, json!({"Use":[{"Copy":local(guard)},"Yes"]})));
        }),
        Box::new(|body, guard| {
            body.statement(assign(
                guard,
                json!({"Use":[{"Const":{"kind":{"Literal":{"Bool":true}}}},"Yes"]}),
            ));
        }),
    ];
    for escape in escapes {
        let mut body = Body::new(1);
        let guard = body.acquire(A);
        escape(&mut body, guard);
        assert_eq!(refused(one(body)), Reason::Escape);
    }
}

#[test]
fn only_guards_are_released() {
    // `mem::drop` of a value that is not a guard.
    let mut body = Body::new(1);
    let value = body.fresh();
    body.mem(MEM_DROP, value);
    assert_eq!(refused(one(body)), Reason::Drop);
    // A precise drop of a lock result.
    let mut body = Body::new(1);
    let (reference, result) = (body.fresh(), body.fresh());
    body.statement(borrow(reference, global(A)));
    body.call(LOCK, vec![moved(local(reference))], result);
    body.release(result);
    assert_eq!(refused(one(body)), Reason::Drop);
    // `unwrap` of a value that is not a lock result.
    let mut body = Body::new(1);
    let (value, guard) = (body.fresh(), body.fresh());
    body.call(UNWRAP, vec![moved(local(value))], guard);
    assert_eq!(refused(one(body)), Reason::Carrier);
}

#[test]
fn control_outside_one_normal_path_is_refused() {
    let mut body = Body::new(1);
    body.end(json!({"Switch":{"discr":{"Copy":local(0)},"targets":{"If":[1,1]}}}));
    assert_eq!(refused(one(body)), Reason::Branch);
    let mut body = Body::new(1);
    body.end(json!({"Goto":{"target":0}}));
    assert_eq!(refused(one(body)), Reason::Loop);
    let mut body = Body::new(1);
    body.end(json!({"Abort":"UnwindTerminate"}));
    assert_eq!(refused(one(body)), Reason::Abort);
    let mut body = Body::new(1);
    body.end(json!("UnwindResume"));
    assert_eq!(refused(one(body)), Reason::Abort);
    // An assertion is followed along its success edge.
    let mut body = Body::new(1);
    body.end(json!({"Assert":{"assert":{"cond":{"Const":{"kind":{"Literal":{"Bool":true}}}},"expected":true},"target":1,"on_unwind":1}}));
    let guard = body.acquire(A);
    body.release(guard);
    assert_eq!(
        operations(&one(body).unwrap(), 0),
        ops(&[("acquire", 0), ("release", 0)])
    );
}

#[test]
fn an_unrepresentable_site_is_refused() {
    for column in [u64::from(u32::MAX), u64::MAX] {
        let mut body = Body::new(1);
        let guard = body.acquire(A);
        body.release(guard);
        let (locals, mut blocks) = body.finish();
        blocks[0]["terminator"]["span"]["data"]["beg"]["col"] = json!(column);
        assert_eq!(
            refused(read(&document(vec![(locals, blocks)]), 1)),
            Reason::Carrier
        );
    }
}

#[test]
fn the_lock_bound_refuses_across_entries() {
    // Four entries of 1025 distinct statics each exceed 4096 locks.
    let (threads, each) = (4, 1025);
    let mut document = document(
        (0..threads)
            .map(|thread| {
                let mut body = Body::new(threads);
                for i in 0..each {
                    let guard = body.acquire(8 + thread * each + i);
                    body.mem(MEM_FORGET, guard);
                }
                body.finish()
            })
            .collect(),
    );
    let globals = document["translated"]["global_decls"]
        .as_array_mut()
        .unwrap();
    while globals.len() < 8 + threads * each {
        let slot = globals.len();
        globals.push(static_(slot, &format!("S{slot}"), "Static", true, mutex()));
    }
    let error = read(&document, threads).unwrap_err();
    assert_eq!((error.reason(), error.entry()), (Reason::Limit, Some(3)));
}

#[test]
fn refusals_read_as_short_phrases() {
    let mut body = Body::new(1);
    let receiver = body.fresh();
    body.statement(borrow(receiver, global(CONSTANT)));
    let result = body.fresh();
    body.call(LOCK, vec![moved(local(receiver))], result);
    assert_eq!(
        one(body).unwrap_err().to_string(),
        "lock skeleton: a lock receiver from a global that is not a static in entry 0 at block 0"
    );
}

#[test]
fn entries_must_be_parameterless_unique_local_functions() {
    let body = Body::new(1);
    assert_eq!(
        refused(read(&document_with(vec![body.finish()], 1), 1)),
        Reason::Entry
    );
    let mut generic = document(vec![Body::new(1).finish()]);
    generic["translated"]["fun_decls"][0]["generics"]["types"] = json!([{"index":0}]);
    assert_eq!(refused(read(&generic, 1)), Reason::Entry);
    let missing = document(vec![Body::new(1).finish()]);
    assert_eq!(refused(read(&missing, 2)), Reason::Control);
    let text = missing.to_string();
    let input = LlbcDocument::try_from(text.as_str()).unwrap();
    assert_eq!(
        locks::skeleton(input, &[]).unwrap_err().reason(),
        Reason::Entry
    );
    let entry: &[&str] = &["fixture", "t0"];
    let many = vec![entry; 65];
    assert_eq!(
        locks::skeleton(input, &many).unwrap_err().reason(),
        Reason::Limit
    );
    assert_eq!(
        locks::skeleton(input, &vec![entry; 64])
            .unwrap()
            .threads()
            .len(),
        64
    );
}

/// A random straight-line program: each step acquires, releases, forgets, or
/// moves a held guard. Remaining guards drop at scope end in reverse order.
#[derive(Clone, Debug)]
enum Step {
    Acquire(usize),
    Release(usize),
    MemDrop(usize),
    Forget(usize),
    Move(usize),
}

fn steps() -> impl Strategy<Value = Vec<Step>> {
    prop::collection::vec((0u8..5, 0usize..8), 0..12).prop_map(|raw| {
        let mut held = 0usize;
        raw.into_iter()
            .map(|(kind, argument)| {
                let step = match (kind, held) {
                    (0, _) | (_, 0) => Step::Acquire(argument % 3),
                    (1, _) => Step::Release(argument % held),
                    (2, _) => Step::MemDrop(argument % held),
                    (3, _) => Step::Forget(argument % held),
                    _ => Step::Move(argument % held),
                };
                match step {
                    Step::Acquire(_) => held += 1,
                    Step::Release(_) | Step::MemDrop(_) | Step::Forget(_) => held -= 1,
                    Step::Move(_) => {}
                }
                step
            })
            .collect()
    })
}

/// Emits a program; returns its body and the operations a reader must report.
fn emit(program: &[Step], offset: usize) -> (Emitted, Expected) {
    let mut body = Body::new(offset);
    let mut held: Vec<(usize, u64)> = vec![];
    let mut expected = vec![];
    for step in program {
        match *step {
            Step::Acquire(static_) => {
                let guard = body.acquire(static_);
                held.push((guard, static_ as u64));
                expected.push(("acquire".to_owned(), static_ as u64));
            }
            Step::Release(i) => {
                let (guard, lock) = held.remove(i);
                body.release(guard);
                expected.push(("release".to_owned(), lock));
            }
            Step::MemDrop(i) => {
                let (guard, lock) = held.remove(i);
                body.mem(MEM_DROP, guard);
                expected.push(("release".to_owned(), lock));
            }
            Step::Forget(i) => {
                let (guard, _) = held.remove(i);
                body.mem(MEM_FORGET, guard);
            }
            Step::Move(i) => {
                let to = body.fresh();
                body.statement(transfer(to, held[i].0));
                held[i].0 = to;
            }
        }
    }
    while let Some((guard, lock)) = held.pop() {
        body.release(guard);
        expected.push(("release".to_owned(), lock));
    }
    (body.finish(), expected)
}

/// Renumbers expected globals into first-acquire lock indices.
fn renumber(threads: &[Vec<(String, u64)>]) -> Vec<Vec<(String, u64)>> {
    let mut order: Vec<u64> = vec![];
    threads
        .iter()
        .map(|thread| {
            thread
                .iter()
                .map(|(op, global)| {
                    let index = order.iter().position(|g| g == global).unwrap_or_else(|| {
                        order.push(*global);
                        order.len() - 1
                    });
                    (op.clone(), index as u64)
                })
                .collect()
        })
        .collect()
}

/// Corruptions that damage the recorded program: a deleted statement, a `Move` made
/// `Copy`, a static retargeted to a `const`, a renamed tag, a removed unwind target, or a
/// block that jumps to itself. A mutation that names another valid program, such as
/// `drop` made `forget` or lock A made lock B, is outside the class, because a correct
/// reader must then read a different skeleton.
fn corrupt(document: &mut Value, choice: usize) -> bool {
    let bodies = document["translated"]["fun_decls"].as_array_mut().unwrap();
    let mut sites = vec![];
    for (f, function) in bodies.iter().enumerate() {
        let Some(blocks) = function
            .pointer("/body/Unstructured/body")
            .and_then(Value::as_array)
        else {
            continue;
        };
        for (b, block) in blocks.iter().enumerate() {
            for s in 0..block["statements"].as_array().unwrap().len() {
                sites.push((f, b, Some(s)));
            }
            sites.push((f, b, None));
        }
    }
    if sites.is_empty() {
        return false;
    }
    let (f, b, s) = sites[choice % sites.len()];
    let block = &mut bodies[f]["body"]["Unstructured"]["body"][b];
    match (s, choice / sites.len() % 5) {
        (Some(s), 0) => {
            block["statements"].as_array_mut().unwrap().remove(s);
        }
        (Some(s), 1) => {
            let text = block["statements"][s]
                .to_string()
                .replacen("\"Move\"", "\"Copy\"", 1);
            block["statements"][s] = serde_json::from_str(&text).unwrap();
        }
        (Some(s), 2) => {
            let text = block["statements"][s].to_string().replacen(
                &format!("\"Global\":{{\"id\":{A}"),
                &format!("\"Global\":{{\"id\":{CONSTANT}"),
                1,
            );
            block["statements"][s] = serde_json::from_str(&text).unwrap();
        }
        (Some(s), _) => {
            let statement = block["statements"][s]["kind"].take();
            block["statements"][s]["kind"] = match statement {
                Value::Object(map) => json!({ "Unknown": map.into_iter().next().unwrap().1 }),
                other => other,
            };
        }
        (None, 0 | 1) => {
            for key in ["Call", "Drop"] {
                if let Some(kind) = block.pointer_mut(&format!("/terminator/kind/{key}")) {
                    kind.as_object_mut().unwrap().remove("on_unwind");
                }
            }
        }
        (None, 2 | 3) => {
            for key in ["Call", "Drop", "Goto"] {
                if let Some(target) = block.pointer_mut(&format!("/terminator/kind/{key}/target")) {
                    *target = json!(b);
                }
            }
        }
        (None, _) => {
            let text = block["terminator"]["kind"]
                .to_string()
                .replacen("\"Move\"", "\"Copy\"", 1);
            block["terminator"]["kind"] = serde_json::from_str(&text).unwrap();
        }
    }
    true
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn a_random_program_reads_back_as_itself(programs in prop::collection::vec(steps(), 1..4)) {
        let (bodies, expected): (Vec<_>, Vec<_>) = programs.iter().map(|p| emit(p, programs.len())).unzip();
        let skeleton = read(&document(bodies), programs.len()).unwrap();
        let read: Vec<_> = (0..programs.len()).map(|i| operations(&skeleton, i)).collect();
        prop_assert_eq!(read, renumber(&expected));
    }

    #[test]
    fn a_corrupted_program_is_refused_or_reads_the_same(
        program in steps(),
        choice in 0usize..4096,
    ) {
        let (body, _) = emit(&program, 1);
        let original = document(vec![body]);
        let expected = read(&original, 1).unwrap();
        let mut changed = original.clone();
        prop_assume!(corrupt(&mut changed, choice));
        if let Ok(skeleton) = read(&changed, 1) {
            prop_assert_eq!(skeleton, expected);
        }
    }
}
