#import "../lib/document.typ": guide, note, status
#show: guide.with("A first replicated document", "Two authors, two machines, no server: write, exchange, collide, erase, forget")

This chapter builds one document that two people edit on two machines. There
is no server, no lock and no coordinator. Edits made at the same place at the
same time both survive, and both machines end with the same text.

Every listing below is a verbatim run of
#link("../../tests/day_one.rs")[`tests/day_one.rs`]. That file is an integration
test: it imports `minerva` as any outside crate would, so it can use only the
public interface, and it fails if a listing here and its code there differ.

= The cast <cast>

Each participant has a _station_ number, a `Composer<Rhapsody>` and a clock.
`Rhapsody` is the sequence store. `Composer` is the way to write to it: it
holds the store together with a _context_, the record of every identity this
participant has seen.

Each write mints a _dot_: a station number and a counter that starts at one. A
dot is the permanent identity of one element. Minerva keeps dots and their
order. What a dot _means_ is yours: here each author keeps a map from dots to
characters.

```rust
struct Author {
    composer: Composer<Rhapsody>,
    clock: Clock<TickCounter>,
    glyphs: BTreeMap<Dot, char>,
}
```

#note[
  One rule is yours to keep and Minerva cannot keep it for you: a dot is never
  minted twice. Give each participant its own station number, and after a
  restart restore the saved state rather than starting empty. A participant
  that starts empty under an old number will mint counters it has used before.
]

`TickCounter` is a deterministic time source, so the example reads the same on
every run.

= Writing is minting <writing>

Ada is station 1 and types `hi`. Each keystroke takes the next dot, places it
after the element before it, and stamps it with a rank from the clock.

```rust
let visible = self.composer.state().store().order();
let anchor = visible
    .last()
    .map_or(Anchor::Origin, |&dot| Anchor::After(dot.into()));
let rank = self.clock.now(0u16);
let (dot, _delta) = self.composer.compose(|assigned| {
    let mut rhapsody = Rhapsody::new();
    assert!(rhapsody.weave(assigned, Locus { anchor, rank }));
    (rhapsody, DotSet::new())
});
```

`order()` reads the document: the dots in sequence. An element sits at a
_locus_: an anchor, which says where it was placed (at the start, or after or
before another element), and a rank.
Elements with the same anchor are siblings. Siblings are ordered by rank,
higher first, then by dot. That rule is fixed; it is what lets two machines
agree without talking.

= Joining is asking what you are owed <joining>

Bea is station 2. She hands Ada her context, takes what Ada has that she
lacks, and copies the characters for those dots.

```rust
let mine = self.composer.state().context().clone();
let owed = other.composer.owed_to(&mine);
let _ = self.composer.absorb(Vouched::trust(other_station, &owed));
for (&dot, &glyph) in &other.glyphs {
    let _ = self.glyphs.entry(dot).or_insert(glyph);
}
```

There is no session and no handshake. `owed_to` computes a difference;
`absorb` merges it. How the bytes travel is your concern. `Vouched::trust`
is where Bea says she accepts this state as coming from station 1; a
deployment that authenticates its peers does so before this line.

The last three lines move the payloads. Dots are unique and a character
never changes, so merging the two maps is a union. That is a property of this
example's payloads, not of Minerva.

= The same place, at the same time <collision>

Ada types `a` after the `i`. Bea has not heard of it and types `!` after the
same `i`. Then they exchange, in either order.

```rust
ada.pull_from(&bea, 2);
bea.pull_from(&ada, 1);
assert_eq!(
    ada.composer.state().store().order(),
    bea.composer.state().store().order(),
    "one document, whatever order the network chose",
);
```

Both characters are in the document on both machines, in the same order.
Nothing was overwritten and nobody arbitrated: `a` and `!` are siblings under
one anchor, and the sibling rule orders them. Equal states also encode to
equal bytes, which the test checks.

= Erasing names what it erases <erasing>

Ada removes her `a`. A removal names the dots it removes. Here it names only
`a`, so Bea's `!` stays. Which dots to name is your choice. The removal
travels like any other change.

```rust
let mut superseded = DotSet::new();
assert!(superseded.insert(dot));
let _ = self.composer.retract(superseded);
```

The element leaves the reading but its place stays, as a tombstone: other
elements may be anchored to it, and another replica may not have heard of the
removal yet.

= Forgetting needs a claim <forgetting>

Removing a tombstone for good is a different operation with a different
price. It is safe only if two things hold. Every replica that will ever write
again has applied the removal. And no write, now or later, anchors a new
element to the tombstone: an element anchored to a place that a replica has
already removed is unreachable there, and its text is stranded. Minerva
cannot see either fact. So the operation takes a `Retired` value that
carries your claim.

```rust
let before = author.composer.state().store().order();
let excised = author.composer.condense(&retired);
assert_eq!(excised, 1, "exactly the retired tombstone is excised");
let store = author.composer.state().store();
assert!(store.locus(a).is_none(), "the locus is gone");
assert_eq!(store.skeleton_len(), 3);
assert_eq!(store.order(), before, "condense never changes the reading");
```

The store shrinks by one place; the reading does not change. In this small
simulation the claim can be checked by eye: both authors are settled, nothing
is in flight, and nobody writes between the scan and the two `condense`
calls.

A fleet needs a discipline for both halves. For the first, Minerva provides
`Retirement`, a tracker over a fixed roster: its result is the set of
removals every member has acknowledged applying. Acknowledgements alone are
not enough. For the second, writers must choose anchors among visible
elements, and no write may be concurrent with the retirement: either writes
stop until every replica has condensed, or the deployment follows a writer
discipline that rules such anchors out.
#link("../../src/metis/rhapsody/condense.rs")[The contract of `condense`]
states the requirement in full. A bare set of dots is not accepted as
authority to forget; `Retired::trust` is the visible place where a caller
supplies the claim itself.

= What was used, and what was not <summary>

One store, one write facade, two reads for the exchange, one removal and one
retirement. Not used: compaction of history across sealed boundaries, moving
an element, marks over ranges and resource budgets. The wire format appears
once, to check that equal states encode to equal bytes. Each of the others
follows the same pattern: typed refusals from Minerva, policy from you.

#let next = [What you may rely on]
The repository guide continues with
#if "repo-root" in sys.inputs {
  link("../../../docs/journey/trust.typ", next)
} else {
  emph(next)
}.
