/-
Commitment atoms over the split testimony machine (S821
intake).

The evidence language of the S813 machine carries one kind of remote
claim: a plane-tagged lower bound. The shipped stack also carries
opaque commitments, caller-minted digests that the doors compare for
equality and refuse on discord. This module adds commitment atoms to
the modeled evidence language and settles how the realizability
theorems must be stated over them.

The carrier. A commitment report is a base report action tagged with
its public claim and its committed payload. The modeled hash is an
opaque function the kernel never evaluates. Each kind of committed
content decodes, through the kind's own decoder, to a content-derived
cut or to nothing. The observer's face of a tagged receipt is the
public tuple and the commitment value, never the payload; the
observer's evidence adds the preimages it retained. Commitment atoms
gate no action: the base machine is untouched, and erasing the tags
of an extended run is a legal base run.

The audit clause. Evidence compiles to base atoms. A settled atom is
itself. A commitment resolved by a retained preimage compiles to a
report of its public claim joined with the decoded content. An
unresolved commitment compiles to its public claim alone. The
observer's own committed sends compile with their content. Every
theorem of the S816-S820 bridge then applies to the compiled
evidence, and this module proves what the compilation owes:
soundness against every extended run, or an explicit collision of a
retained and an actual preimage carried with the occurrence it was
met on; exact lifting of every base witness of the compiled evidence
into the extended fiber when every commitment is resolved; the
observer's row fixed across the extended fiber; invariance of the
compiled evidence under any change of the hash and the decoder
outside the retained bytes; monotonicity of the least closed floor
under a later reveal; and neutrality on commitment-free evidence.

The boundary. The unrestricted constructive completeness statement,
"for every cut outside the row, a same-evidence run omitting it or a
collision", is false. On the two-content carrier with an injective
hash the unresolved value has one preimage, every extended run forces
its content at the reporter, the compiled fiber omits it, and no
collision exists. The same evidence under a hash agreeing on the
retained bytes has an extended run omitting it. So the compiled row
is a function of the evidence and the semantic forced cut is not.
On the colliding carrier the resolved row is unsound against a
same-evidence run, and refinement returns the artifact.

Non-claims. No probability, no injectivity premise, and no
collision-resistance premise enter any theorem; every positive result
holds for every function from preimages to values. No content cites a
nested commitment. Reports on both planes may be tagged; the
closed-floor theorems read the delivery plane. These declarations
prove no property of the shipped commitment doors; the Rust suite
pins the equality-only carrier at model size
(`minerva/src/metis/tests/history/commitment_audit.rs`), and this file is the
authority on quantifier scope at arbitrary size.
-/
import MinervaOrder.FloorFamily
import MinervaOrder.HistoryTreeSoundness

namespace MinervaOrder
namespace CommitmentRealizability

open FrontierRealizability (Cut cjoin czero le_cjoin_left le_cjoin_right
  cjoin_le czero_le)
open TwoPlaneRealizability (Plane Act Config Atom init apply runOn Legal
  view evidence Fib foldJoin foldJoin_le le_foldJoin reportRow
  selfDelivered selfDelivered_evidence planeCut evidence_atom_sound
  wf_init view_report ClosedFloor endpoint_closedFloor leastFloor
  leastFloor_le leastFloor_closedFloor leastFloor_attained SameSkeleton
  Station obs author reporter one)
open HistoryTree (Outcome)

/-! ## The hash kernel

An opaque function from preimages to values, compared only through
equality. The only cryptographic step any theorem below makes is a
decidable case split on two available preimages. -/

section Hash

variable {Preimage Commitment : Type*} [DecidableEq Preimage]
  [DecidableEq Commitment]

/-- Two distinct preimages with one value under the opaque function.
The two equations are the certificates the kernel carries; preimage
disequality is the artifact's content. -/
structure Collision (hash : Preimage → Commitment) where
  first : Preimage
  second : Preimage
  inputs_ne : first ≠ second
  outputs_eq : hash first = hash second

/-- Binary binding: two available preimages of one value are equal, or
they are a collision. -/
def bind (hash : Preimage → Commitment) (x y : Preimage)
    (h : hash x = hash y) : Outcome (x = y) (Collision hash) :=
  if hxy : x = y then .ok hxy else .bad ⟨x, y, hxy, h⟩

/-- The retained preimages resolve consistently: no two distinct held
preimages share a value. -/
def Consistent (hash : Preimage → Commitment) (held : List Preimage) :
    Prop :=
  ∀ x ∈ held, ∀ y ∈ held, hash x = hash y → x = y

/-- Possession normalization: a finite scan returns consistency or a
pair of distinct held preimages under one value. -/
def normalize (hash : Preimage → Commitment) :
    (held : List Preimage) → Outcome (Consistent hash held) (Collision hash)
  | [] => .ok fun _ hx => absurd hx List.not_mem_nil
  | x :: rest =>
      match hfind : rest.find? fun y => decide (hash y = hash x ∧ y ≠ x) with
      | some y =>
          have hy := List.find?_some hfind
          .bad ⟨y, x, (of_decide_eq_true hy).2, (of_decide_eq_true hy).1⟩
      | none =>
          match normalize hash rest with
          | .bad coll => .bad coll
          | .ok hrest => .ok (by
              have hno : ∀ y ∈ rest, hash y = hash x → y = x := by
                intro y hy hxy
                by_contra hne
                exact List.find?_eq_none.mp hfind y hy (decide_eq_true ⟨hxy, hne⟩)
              intro a ha b hb hab
              rcases List.mem_cons.mp ha with ha' | ha'
              · rcases List.mem_cons.mp hb with hb' | hb'
                · rw [ha', hb']
                · rw [ha'] at hab ⊢
                  exact (hno b hb' hab.symm).symm
              · rcases List.mem_cons.mp hb with hb' | hb'
                · rw [hb'] at hab ⊢
                  exact hno a ha' hab
                · exact hrest a ha' b hb' hab)

/-- The retained preimage resolving a value, if any: the first held
preimage under it. -/
def resolve (hash : Preimage → Commitment) (held : List Preimage)
    (v : Commitment) : Option Preimage :=
  held.find? fun x => decide (hash x = v)

omit [DecidableEq Preimage] in
theorem resolve_spec {hash : Preimage → Commitment} {held : List Preimage}
    {v : Commitment} {x : Preimage} (h : resolve hash held v = some x) :
    x ∈ held ∧ hash x = v := by
  have hx := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hx⟩

omit [DecidableEq Preimage] in
theorem resolve_none {hash : Preimage → Commitment} {held : List Preimage}
    {v : Commitment} (h : resolve hash held v = none) :
    ∀ x ∈ held, hash x ≠ v :=
  fun x hx hxv => List.find?_eq_none.mp h x hx (decide_eq_true hxv)

omit [DecidableEq Preimage] in
theorem resolve_nil (hash : Preimage → Commitment) (v : Commitment) :
    resolve hash [] v = none :=
  rfl

omit [DecidableEq Preimage] in
/-- A resolution survives a later reveal: appending held preimages
keeps the first match. -/
theorem resolve_append {hash : Preimage → Commitment} {held more : List Preimage}
    {v : Commitment} {x : Preimage} (h : resolve hash held v = some x) :
    resolve hash (held ++ more) v = some x := by
  unfold resolve at *
  rw [List.find?_append, h]
  rfl

omit [DecidableEq Preimage] in
/-- Resolution reads the hash only on the held preimages. -/
theorem resolve_congr {hash hash' : Preimage → Commitment}
    {held : List Preimage} (h : ∀ x ∈ held, hash x = hash' x)
    (v : Commitment) : resolve hash held v = resolve hash' held v := by
  induction held with
  | nil => rfl
  | cons x rest ih =>
      have hx := h x List.mem_cons_self
      have hrest := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      unfold resolve at *
      rw [List.find?_cons, List.find?_cons, hx, hrest]

end Hash

/-! ## The extended language

Tagged actions over the S813 machine. A tag rides a report action and
names the public claim and the committed payload; the base threshold
is exactly the claim joined with the decoded content, which is what
the sender's truthful send door read. The observer's face of a tagged
receipt carries the value, not the payload. -/

section Language

variable {P : Type*} [DecidableEq P]
variable {Preimage Commitment : Type*} [DecidableEq Preimage]
  [DecidableEq Commitment]

/-- The content-derived cut of a payload under a kind's decoder: the
decoded citations, or bottom when the bytes decode to nothing
valid. -/
def hiddenCut (hidden : Preimage → Option (Cut P)) (x : Preimage) : Cut P :=
  (hidden x).getD (czero P)

/-- A commitment tag: the public claim and the committed payload. -/
structure Tag (P Preimage : Type*) where
  /-- The public lower-bound claim. -/
  claim : Cut P
  /-- The committed content. -/
  payload : Preimage

/-- A base action with an optional commitment tag. -/
abbrev XAct (P Preimage : Type*) := Act P × Option (Tag P Preimage)

/-- Erase the tags. -/
def erase (xtr : List (XAct P Preimage)) : List (Act P) :=
  xtr.map Prod.fst

omit [DecidableEq P] [DecidableEq Preimage] [DecidableEq Commitment] in
theorem erase_cons (p : XAct P Preimage) (xtr : List (XAct P Preimage)) :
    erase (p :: xtr) = p.1 :: erase xtr :=
  rfl

/-- A tag is legal on a report action whose threshold is exactly the
public claim joined with the decoded content. -/
def TagOk (hidden : Preimage → Option (Cut P)) :
    Act P → Tag P Preimage → Prop
  | .send _ _ _ w, t => w = cjoin t.claim (hiddenCut hidden t.payload)
  | .recv _ _ _ w, t => w = cjoin t.claim (hiddenCut hidden t.payload)
  | .mint _, _ => False
  | .receive _ _ _, _ => False
  | .deliver _ _ _, _ => False

/-- An untagged action, or a legally tagged report action. -/
def WellTagged (hidden : Preimage → Option (Cut P)) :
    XAct P Preimage → Prop
  | (act, some t) => TagOk hidden act t
  | (_, none) => True

instance decidableTagOk [Fintype P] (hidden : Preimage → Option (Cut P)) :
    ∀ (act : Act P) (t : Tag P Preimage), Decidable (TagOk hidden act t)
  | .send _ _ _ w, t =>
      inferInstanceAs (Decidable (w = cjoin t.claim (hiddenCut hidden t.payload)))
  | .recv _ _ _ w, t =>
      inferInstanceAs (Decidable (w = cjoin t.claim (hiddenCut hidden t.payload)))
  | .mint _, _ => isFalse fun h => h
  | .receive _ _ _, _ => isFalse fun h => h
  | .deliver _ _ _, _ => isFalse fun h => h

instance decidableWellTagged [Fintype P] (hidden : Preimage → Option (Cut P)) :
    ∀ p : XAct P Preimage, Decidable (WellTagged hidden p)
  | (act, some t) => inferInstanceAs (Decidable (TagOk hidden act t))
  | (_, none) => isTrue trivial

/-- Every tag in the run is legal. -/
def Tagged (hidden : Preimage → Option (Cut P)) (xtr : List (XAct P Preimage)) :
    Prop :=
  ∀ p ∈ xtr, WellTagged hidden p

instance decidableTagged [Fintype P] (hidden : Preimage → Option (Cut P))
    (xtr : List (XAct P Preimage)) : Decidable (Tagged hidden xtr) :=
  inferInstanceAs (Decidable (∀ p ∈ xtr, WellTagged hidden p))

/-- One observer-local history entry of the extended language. -/
inductive XAtom (P Preimage Commitment : Type*) where
  /-- A base atom. -/
  | settled (atom : Atom P) : XAtom P Preimage Commitment
  /-- The observer received a commitment from `source` on `plane`
  carrying `value` and the public `claim`. -/
  | commit (source : P) (plane : Plane) (value : Commitment) (claim : Cut P) :
      XAtom P Preimage Commitment
  /-- The observer emitted a commitment toward `target` on `plane`
  with the public `claim` and its own `payload`. -/
  | commitSent (target : P) (plane : Plane) (claim : Cut P) (payload : Preimage) :
      XAtom P Preimage Commitment

instance decidableEqXAtom [Fintype P] :
    DecidableEq (XAtom P Preimage Commitment) := fun x y =>
  match x, y with
  | .settled a, .settled b => decidable_of_iff (a = b) (by simp)
  | .commit s pl v c, .commit t pl' w d =>
      decidable_of_iff (s = t ∧ pl = pl' ∧ v = w ∧ c = d) (by simp)
  | .commitSent s pl c x, .commitSent t pl' d y =>
      decidable_of_iff (s = t ∧ pl = pl' ∧ c = d ∧ x = y) (by simp)
  | .settled _, .commit _ _ _ _ => .isFalse nofun
  | .settled _, .commitSent _ _ _ _ => .isFalse nofun
  | .commit _ _ _ _, .settled _ => .isFalse nofun
  | .commit _ _ _ _, .commitSent _ _ _ _ => .isFalse nofun
  | .commitSent _ _ _ _, .settled _ => .isFalse nofun
  | .commitSent _ _ _ _, .commit _ _ _ _ => .isFalse nofun

/-- The observer's exact evidence: its history and the preimages it
retained. -/
structure XEvidence (P Preimage Commitment : Type*) where
  /-- The observer-local history. -/
  atoms : List (XAtom P Preimage Commitment)
  /-- The retained preimages, in order of reveal. -/
  held : List Preimage

/-- An extended run: tagged actions and the observer's retained
preimages. -/
structure XRun (P Preimage : Type*) where
  /-- The tagged actions. -/
  acts : List (XAct P Preimage)
  /-- The observer's retained preimages. -/
  held : List Preimage

/-- The observer-visible face of one tagged action. A tagged receipt
shows the value of the payload, never the payload. -/
def xview (hash : Preimage → Commitment) (o : P) (c : Config P) :
    XAct P Preimage → Option (XAtom P Preimage Commitment)
  | (act, none) => (view o c act).map .settled
  | (.mint a, some _) => (view o c (.mint a)).map .settled
  | (.receive s a k, some _) => (view o c (.receive s a k)).map .settled
  | (.deliver s a k, some _) => (view o c (.deliver s a k)).map .settled
  | (.send s d pl _, some t) =>
      if s = o then some (.commitSent d pl t.claim t.payload) else none
  | (.recv d s pl _, some t) =>
      if d = o then some (.commit s pl (hash t.payload) t.claim) else none

/-- The observer's history along an extended run. -/
def xevidence (hash : Preimage → Commitment) (o : P) (c : Config P) :
    List (XAct P Preimage) → List (XAtom P Preimage Commitment)
  | [] => []
  | (act, t) :: xtr =>
      (xview hash o c (act, t)).toList ++ xevidence hash o (apply c act) xtr

/-- The extended fiber: legal tagged runs from the initial state
carrying the exact evidence. -/
def XFib (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    (o : P) (E : XEvidence P Preimage Commitment) : Set (XRun P Preimage) :=
  {r | Legal (init P) (erase r.acts) ∧ Tagged hidden r.acts ∧
    xevidence hash o (init P) r.acts = E.atoms ∧ r.held = E.held}

/-! ### Compilation

The possession-gated dispatcher. Public consequences fold
unconditionally; content-derived consequences fold only through a
retained preimage. -/

/-- The content-derived cut a value resolves to: the decoded content
of the first retained preimage under it, or bottom. -/
def resolvedCut (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    (held : List Preimage) (v : Commitment) : Cut P :=
  match resolve hash held v with
  | some x => hiddenCut hidden x
  | none => czero P

/-- Compile one extended atom to a base atom. -/
def compileAtom (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    (held : List Preimage) : XAtom P Preimage Commitment → Atom P
  | .settled a => a
  | .commit s pl v claim => .report s pl (cjoin claim (resolvedCut hash hidden held v))
  | .commitSent d pl claim x => .sent d pl (cjoin claim (hiddenCut hidden x))

/-- Compile the observer's exact evidence to base evidence. -/
def compile (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    (E : XEvidence P Preimage Commitment) : List (Atom P) :=
  E.atoms.map (compileAtom hash hidden E.held)

/-- Whether an atom's commitment, if any, resolves through the held
preimages. -/
def resolvedAtom (hash : Preimage → Commitment) (held : List Preimage) :
    XAtom P Preimage Commitment → Bool
  | .commit _ _ v _ => (resolve hash held v).isSome
  | .settled _ => true
  | .commitSent _ _ _ _ => true

/-- Every commitment in the evidence resolves. -/
def Resolved (hash : Preimage → Commitment) (E : XEvidence P Preimage Commitment) :
    Prop :=
  ∀ a ∈ E.atoms, resolvedAtom hash E.held a = true

instance decidableResolved (hash : Preimage → Commitment)
    (E : XEvidence P Preimage Commitment) : Decidable (Resolved hash E) :=
  inferInstanceAs (Decidable (∀ a ∈ E.atoms, resolvedAtom hash E.held a = true))

/-- The preimages the compilation may read: the retained ones and the
observer's own committed payloads. -/
def known (E : XEvidence P Preimage Commitment) : List Preimage :=
  E.held ++ E.atoms.filterMap fun a =>
    match a with
    | .commitSent _ _ _ x => some x
    | _ => none

end Language

/-! ## Faces and binding

Two relations between an extended atom and the base atom behind it.
`Faces` holds unconditionally: the base atom carries the actual
payload's content. `Bound` holds after successful binding: a resolved
commitment's retained preimage is the actual payload. -/

section Binding

variable {P : Type*} [DecidableEq P]
variable {Preimage Commitment : Type*} [DecidableEq Preimage]
  [DecidableEq Commitment]

/-- The unconditional face relation. -/
inductive Faces (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P)) :
    XAtom P Preimage Commitment → Atom P → Prop
  | settled (a : Atom P) : Faces hash hidden (.settled a) a
  | commit (s : P) (pl : Plane) (claim : Cut P) (y : Preimage) :
      Faces hash hidden (.commit s pl (hash y) claim)
        (.report s pl (cjoin claim (hiddenCut hidden y)))
  | sent (d : P) (pl : Plane) (claim : Cut P) (x : Preimage) :
      Faces hash hidden (.commitSent d pl claim x)
        (.sent d pl (cjoin claim (hiddenCut hidden x)))

/-- The relation after binding. -/
inductive Bound (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    (held : List Preimage) : XAtom P Preimage Commitment → Atom P → Prop
  | settled (a : Atom P) : Bound hash hidden held (.settled a) a
  | unresolved (s : P) (pl : Plane) (claim : Cut P) (y : Preimage)
      (h : resolve hash held (hash y) = none) :
      Bound hash hidden held (.commit s pl (hash y) claim)
        (.report s pl (cjoin claim (hiddenCut hidden y)))
  | resolved (s : P) (pl : Plane) (claim : Cut P) (x : Preimage)
      (h : resolve hash held (hash x) = some x) :
      Bound hash hidden held (.commit s pl (hash x) claim)
        (.report s pl (cjoin claim (hiddenCut hidden x)))
  | sent (d : P) (pl : Plane) (claim : Cut P) (x : Preimage) :
      Bound hash hidden held (.commitSent d pl claim x)
        (.sent d pl (cjoin claim (hiddenCut hidden x)))

/-- Threshold domination between base atoms of one shape. -/
inductive Dominates : Atom P → Atom P → Prop
  | refl (a : Atom P) : Dominates a a
  | report (s : P) (pl : Plane) (v w : Cut P) (h : v ≤ w) :
      Dominates (.report s pl v) (.report s pl w)
  | sent (d : P) (pl : Plane) (v w : Cut P) (h : v ≤ w) :
      Dominates (.sent d pl v) (.sent d pl w)

/-- A collision met while transporting a retained preimage onto the
occurrence it resolves, with the occurrence's public face. -/
structure Artifact (P : Type*) {Preimage Commitment : Type*}
    (hash : Preimage → Commitment) extends Collision hash where
  /-- The peer whose commitment was being transported. -/
  source : P
  /-- The plane the commitment bounds. -/
  plane : Plane
  /-- The public claim of the occurrence. -/
  claim : Cut P

/-- The collision scan: the first observer-received commitment whose
retained preimage differs from the actual payload. -/
def artifactOf (hash : Preimage → Commitment) (o : P) (held : List Preimage) :
    List (XAct P Preimage) → Option (Artifact P hash)
  | [] => none
  | (.recv d s pl _, some t) :: xtr =>
      if d = o then
        match resolve hash held (hash t.payload) with
        | some x =>
            if hne : x = t.payload then artifactOf hash o held xtr
            else if hx : hash x = hash t.payload then
              some ⟨⟨x, t.payload, hne, hx⟩, s, pl, t.claim⟩
            else artifactOf hash o held xtr
        | none => artifactOf hash o held xtr
      else artifactOf hash o held xtr
  | _ :: xtr => artifactOf hash o held xtr

omit [DecidableEq P] [DecidableEq Preimage] [DecidableEq Commitment] in
theorem forall₂_toList_append {α β : Type*} {R : α → β → Prop}
    {a : Option α} {b : Option β} {l : List α} {l' : List β}
    (h : Option.Rel R a b) (h' : List.Forall₂ R l l') :
    List.Forall₂ R (a.toList ++ l) (b.toList ++ l') := by
  cases h with
  | none => exact h'
  | some hab => exact List.Forall₂.cons hab h'

omit [DecidableEq P] [DecidableEq Preimage] [DecidableEq Commitment] in
theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} {a : α} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → a ∈ l → ∃ b ∈ l', R a b
  | _, _, .nil, h => absurd h List.not_mem_nil
  | _, _, .cons hab h, ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, hr⟩ := forall₂_mem_left h ha
        exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

omit [DecidableEq Preimage] [DecidableEq Commitment] in
/-- Every tagged run's extended history faces its erased history atom
by atom. -/
theorem faces (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    (o : P) (c : Config P) (xtr : List (XAct P Preimage)) (ht : Tagged hidden xtr) :
    List.Forall₂ (Faces hash hidden) (xevidence hash o c xtr) (evidence o c (erase xtr)) := by
  induction xtr generalizing c with
  | nil => exact List.Forall₂.nil
  | cons p xtr ih =>
      obtain ⟨act, tag⟩ := p
      have htail : Tagged hidden xtr := fun q hq => ht q (List.mem_cons_of_mem _ hq)
      have hhead : WellTagged hidden (act, tag) := ht _ List.mem_cons_self
      rw [erase_cons]
      refine forall₂_toList_append ?_ (ih (apply c act) htail)
      cases tag with
      | none =>
          cases hv : view o c act with
          | none => simp [xview, hv]
          | some a =>
              simp only [xview, hv, Option.map_some]
              exact Option.Rel.some (Faces.settled a)
      | some t =>
          cases act with
          | mint a => exact absurd hhead id
          | receive s a k => exact absurd hhead id
          | deliver s a k => exact absurd hhead id
          | send s d pl w =>
              have hw : w = cjoin t.claim (hiddenCut hidden t.payload) := hhead
              subst hw
              by_cases hs : s = o
              · simp only [xview, view, hs, if_true]
                exact Option.Rel.some (Faces.sent d pl t.claim t.payload)
              · simp [xview, view, hs]
          | recv d s pl w =>
              have hw : w = cjoin t.claim (hiddenCut hidden t.payload) := hhead
              subst hw
              by_cases hd : d = o
              · simp only [xview, view, hd, if_true]
                exact Option.Rel.some (Faces.commit s pl t.claim t.payload)
              · simp [xview, view, hd]

theorem artifactOf_cons_none {hash : Preimage → Commitment} {o : P}
    {held : List Preimage} {p : XAct P Preimage} {xtr : List (XAct P Preimage)}
    (h : artifactOf hash o held (p :: xtr) = none) :
    artifactOf hash o held xtr = none := by
  obtain ⟨act, tag⟩ := p
  cases tag with
  | none => cases act <;> simpa [artifactOf] using h
  | some t =>
      cases act with
      | mint a => simpa [artifactOf] using h
      | receive s a k => simpa [artifactOf] using h
      | deliver s a k => simpa [artifactOf] using h
      | send s d pl w => simpa [artifactOf] using h
      | recv d s pl w =>
          simp only [artifactOf] at h
          split at h
          · split at h
            · split at h
              · exact h
              · split at h
                · exact absurd h (Option.some_ne_none _)
                · exact h
            · exact h
          · exact h

/-- Every tagged run with no artifact binds its extended history to
its erased history atom by atom. -/
theorem bound (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    (o : P) (held : List Preimage) (c : Config P) (xtr : List (XAct P Preimage))
    (ht : Tagged hidden xtr) (hart : artifactOf hash o held xtr = none) :
    List.Forall₂ (Bound hash hidden held) (xevidence hash o c xtr)
      (evidence o c (erase xtr)) := by
  induction xtr generalizing c with
  | nil => exact List.Forall₂.nil
  | cons p xtr ih =>
      obtain ⟨act, tag⟩ := p
      have htail : Tagged hidden xtr := fun q hq => ht q (List.mem_cons_of_mem _ hq)
      have hhead : WellTagged hidden (act, tag) := ht _ List.mem_cons_self
      have hrest := ih (apply c act) htail (artifactOf_cons_none hart)
      rw [erase_cons]
      refine forall₂_toList_append ?_ hrest
      cases tag with
      | none =>
          cases hv : view o c act with
          | none => simp [xview, hv]
          | some a =>
              simp only [xview, hv, Option.map_some]
              exact Option.Rel.some (Bound.settled a)
      | some t =>
          cases act with
          | mint a => exact absurd hhead id
          | receive s a k => exact absurd hhead id
          | deliver s a k => exact absurd hhead id
          | send s d pl w =>
              have hw : w = cjoin t.claim (hiddenCut hidden t.payload) := hhead
              subst hw
              by_cases hs : s = o
              · simp only [xview, view, hs, if_true]
                exact Option.Rel.some (Bound.sent d pl t.claim t.payload)
              · simp [xview, view, hs]
          | recv d s pl w =>
              have hw : w = cjoin t.claim (hiddenCut hidden t.payload) := hhead
              subst hw
              by_cases hd : d = o
              · simp only [xview, view, hd, if_true]
                refine Option.Rel.some ?_
                simp only [artifactOf, hd, if_true] at hart
                cases hr : resolve hash held (hash t.payload) with
                | none => exact Bound.unresolved s pl t.claim t.payload hr
                | some x =>
                    simp only [hr] at hart
                    have hx : hash x = hash t.payload := (resolve_spec hr).2
                    by_cases hne : x = t.payload
                    · subst hne
                      exact Bound.resolved s pl t.claim _ hr
                    · rw [dif_neg hne, dif_pos hx] at hart
                      exact absurd hart (Option.some_ne_none _)
              · simp [xview, view, hd]

omit [DecidableEq P] [DecidableEq Preimage] in
/-- A bound pair dominates: the compiled atom is the base atom when
resolved, and its public claim alone lies below the base atom when
opaque. -/
theorem Bound.dominates {hash : Preimage → Commitment} {hidden : Preimage → Option (Cut P)}
    {held : List Preimage} {a : XAtom P Preimage Commitment} {b : Atom P}
    (h : Bound hash hidden held a b) : Dominates (compileAtom hash hidden held a) b := by
  cases h with
  | settled _ => exact .refl _
  | unresolved s pl claim y hr =>
      simp only [compileAtom, resolvedCut, hr]
      exact .report s pl _ _ (cjoin_le (le_cjoin_left _ _)
        (le_trans (czero_le _) (le_cjoin_right _ _)))
  | resolved s pl claim x hr =>
      simp only [compileAtom, resolvedCut, hr]
      exact .refl _
  | sent d pl claim x => exact .refl _

omit [DecidableEq P] [DecidableEq Preimage] in
/-- A bound pair over a resolving commitment is an equality. -/
theorem Bound.eq_of_resolved {hash : Preimage → Commitment}
    {hidden : Preimage → Option (Cut P)} {held : List Preimage}
    {a : XAtom P Preimage Commitment} {b : Atom P}
    (h : Bound hash hidden held a b) (hres : resolvedAtom hash held a = true) :
    compileAtom hash hidden held a = b := by
  cases h with
  | settled _ => rfl
  | unresolved s pl claim y hr =>
      simp [resolvedAtom, hr] at hres
  | resolved s pl claim x hr =>
      simp only [compileAtom, resolvedCut, hr]
  | sent d pl claim x => rfl

omit [DecidableEq P] [DecidableEq Preimage] in
theorem forall₂_dominates {hash : Preimage → Commitment}
    {hidden : Preimage → Option (Cut P)} {held : List Preimage}
    {A : List (XAtom P Preimage Commitment)} {B : List (Atom P)}
    (h : List.Forall₂ (Bound hash hidden held) A B) :
    List.Forall₂ Dominates (A.map (compileAtom hash hidden held)) B :=
  List.forall₂_map_left_iff.mpr (h.imp fun _ _ hab => hab.dominates)

omit [DecidableEq P] [DecidableEq Preimage] in
theorem map_eq_of_bound {hash : Preimage → Commitment}
    {hidden : Preimage → Option (Cut P)} {held : List Preimage} :
    ∀ {A : List (XAtom P Preimage Commitment)} {B : List (Atom P)},
      (∀ a ∈ A, resolvedAtom hash held a = true) →
      List.Forall₂ (Bound hash hidden held) A B →
      A.map (compileAtom hash hidden held) = B
  | _, _, _, .nil => rfl
  | _, _, hres, .cons hab h => by
      rw [List.map_cons, hab.eq_of_resolved (hres _ List.mem_cons_self),
        map_eq_of_bound (fun a ha => hres a (List.mem_cons_of_mem _ ha)) h]

end Binding

/-! ## Rows under domination

The report rows of dominated evidence sit below the dominating
evidence's rows, so a closed floor of the dominating evidence is a
closed floor of the dominated evidence. The observer's own row reads
only settled atoms and is fixed across faces. -/

section Rows

variable {P : Type*} [DecidableEq P]
variable {Preimage Commitment : Type*} [DecidableEq Preimage]
  [DecidableEq Commitment]

omit [DecidableEq P] in
theorem foldJoin_mono {α β : Type*} {R : α → β → Prop}
    {g : α → Option (Cut P)} {g' : β → Option (Cut P)}
    (hg : ∀ a b, R a b → ∀ v, g a = some v → ∃ w, g' b = some w ∧ v ≤ w)
    {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    foldJoin g l ≤ foldJoin g' l' :=
  foldJoin_le fun a ha v hv => by
    obtain ⟨b, hb, hab⟩ := forall₂_mem_left h ha
    obtain ⟨w, hw, hvw⟩ := hg a b hab v hv
    exact le_trans hvw (le_foldJoin hb hw)

theorem reportRow_mono {E E' : List (Atom P)} (h : List.Forall₂ Dominates E E')
    (pl : Plane) (q : P) : reportRow pl E q ≤ reportRow pl E' q := by
  refine foldJoin_mono ?_ h
  intro a b hab v hv
  cases hab with
  | refl _ => exact ⟨v, hv, le_refl v⟩
  | report s pl' v' w hvw =>
      simp only at hv
      split_ifs at hv with hc
      · exact ⟨w, by simp [hc], Option.some.inj hv ▸ hvw⟩
  | sent d pl' v' w hvw => simp at hv

/-- Domination weakens the seed clause only. -/
theorem closedFloor_weaken {o : P} {E E' : List (Atom P)} {c : Config P}
    {Q : P → Cut P} (h : List.Forall₂ Dominates E E')
    (hQ : ClosedFloor o E' c Q) : ClosedFloor o E c Q :=
  { hQ with seeded := fun s => le_trans (reportRow_mono h .delivery s) (hQ.seeded s) }

omit [DecidableEq P] [DecidableEq Preimage] in
/-- The observer's delivery row reads only settled atoms. -/
theorem selfDelivered_faces {hash : Preimage → Commitment}
    {hidden : Preimage → Option (Cut P)} (held : List Preimage) (o : P) :
    ∀ {A : List (XAtom P Preimage Commitment)} {B : List (Atom P)},
      List.Forall₂ (Faces hash hidden) A B → ∀ b : Cut P,
      selfDelivered o b (A.map (compileAtom hash hidden held)) = selfDelivered o b B
  | _, _, .nil, _ => rfl
  | _, _, .cons hab h, b => by
      cases hab with
      | settled _ =>
          rename_i a _ _
          cases a <;> simp only [List.map_cons, compileAtom, selfDelivered] <;>
            exact selfDelivered_faces held o h _
      | commit s pl claim y =>
          simp only [List.map_cons, compileAtom, selfDelivered]
          exact selfDelivered_faces held o h b
      | sent d pl claim x =>
          simp only [List.map_cons, compileAtom, selfDelivered]
          exact selfDelivered_faces held o h b

end Rows

/-! ## Refinement

The theorem package over the extended fiber. Erasure lands in a base
fiber whose evidence dominates the compiled evidence, or a relevant
collision is returned; the observer's row is fixed; the least closed
floor of the compiled evidence lies below every same-skeleton
extended endpoint, or a collision is returned. -/

section Refinement

variable {P : Type*} [DecidableEq P]
variable {Preimage Commitment : Type*} [DecidableEq Preimage]
  [DecidableEq Commitment]
variable {hash : Preimage → Commitment} {hidden : Preimage → Option (Cut P)}
  {o : P} {E : XEvidence P Preimage Commitment}

/-- The compiled evidence is bound to the erased run's evidence, or
the transport of a retained preimage onto its occurrence fails and the
artifact is returned. -/
def refine {r : XRun P Preimage} (hr : r ∈ XFib hash hidden o E) :
    Outcome
      (List.Forall₂ (Bound hash hidden E.held) E.atoms (evidence o (init P) (erase r.acts)))
      (Artifact P hash) :=
  match h : artifactOf hash o E.held r.acts with
  | some art => .bad art
  | none => .ok (by
      rw [← hr.2.2.1]
      exact bound hash hidden o E.held (init P) r.acts hr.2.1 h)

omit [DecidableEq Preimage] in
/-- The observer's delivery endpoint is a function of the compiled
evidence. -/
theorem endpoint_delivered_observer {r : XRun P Preimage}
    (hr : r ∈ XFib hash hidden o E) :
    (runOn (init P) (erase r.acts)).delivered o
      = selfDelivered o (czero P) (compile hash hidden E) := by
  rw [← selfDelivered_evidence o (init P),
    ← selfDelivered_faces E.held o (faces hash hidden o (init P) r.acts hr.2.1),
    hr.2.2.1]
  rfl

/-- The erased endpoint is a closed floor of the compiled evidence, or
the artifact is returned. -/
def floorOrArtifact {r : XRun P Preimage} (hr : r ∈ XFib hash hidden o E) :
    Outcome
      (ClosedFloor o (compile hash hidden E) (runOn (init P) (erase r.acts))
        (runOn (init P) (erase r.acts)).delivered)
      (Artifact P hash) :=
  match refine hr with
  | .bad art => .bad art
  | .ok hb =>
      .ok (closedFloor_weaken (forall₂_dominates hb)
        (endpoint_closedFloor (E := evidence o (init P) (erase r.acts)) ⟨hr.1, rfl⟩))

/-- The least closed floor of the compiled evidence at one extended
witness lies below the delivery endpoint of every same-skeleton
extended run, or the artifact is returned. -/
def leastFloorBelow {r r' : XRun P Preimage} (hr : r ∈ XFib hash hidden o E)
    (hr' : r' ∈ XFib hash hidden o E)
    (hsk : SameSkeleton (erase r.acts) (erase r'.acts)) :
    Outcome
      (∀ s, leastFloor o (compile hash hidden E) (runOn (init P) (erase r.acts)) s
        ≤ (runOn (init P) (erase r'.acts)).delivered s)
      (Artifact P hash) :=
  match floorOrArtifact hr' with
  | .bad art => .bad art
  | .ok hQ =>
      .ok fun s => leastFloor_le
        (hQ.congr (by rw [endpoint_delivered_observer hr', endpoint_delivered_observer hr])
          hsk.1.symm hsk.2.2.symm) s

omit [DecidableEq Preimage] [DecidableEq Commitment] in
/-- The public face alone: a received commitment bounds the source's
named plane by its claim joined with the content of some payload
under its value. The payload is not named. -/
theorem commit_bounds_plane {r : XRun P Preimage} (hr : r ∈ XFib hash hidden o E)
    {s : P} {pl : Plane} {v : Commitment} {claim : Cut P}
    (ha : XAtom.commit s pl v claim ∈ E.atoms) :
    ∃ y, hash y = v ∧
      cjoin claim (hiddenCut hidden y) ≤ planeCut (runOn (init P) (erase r.acts)) pl s := by
  have hf := faces hash hidden o (init P) r.acts hr.2.1
  rw [hr.2.2.1] at hf
  obtain ⟨b, hb, hab⟩ := forall₂_mem_left hf ha
  cases hab with
  | commit s pl claim y =>
      exact ⟨y, rfl, (evidence_atom_sound (wf_init (P := P)) hr.1 _ hb).1 s pl _ rfl⟩

end Refinement

/-! ## Lifting

When every commitment resolves, every base witness of the compiled
evidence lifts to an extended run with the same erased actions, so
the least closed floor is attained inside the extended fiber. -/

section Lifting

variable {P : Type*} [DecidableEq P]
variable {Preimage Commitment : Type*} [DecidableEq Preimage]
  [DecidableEq Commitment]

/-- Only an observer report emission emits a sent atom. -/
theorem view_sent {o : P} {c : Config P} {act : Act P} {d : P}
    {pl : Plane} {v : Cut P}
    (h : view o c act = some (.sent d pl v)) :
    act = .send o d pl v := by
  cases act with
  | mint a =>
      simp only [view] at h
      split at h <;> simp_all
  | receive t a k =>
      simp only [view] at h
      split at h <;> simp_all
  | deliver t a k =>
      simp only [view] at h
      split at h <;> simp_all
  | recv e t pl' w =>
      simp only [view] at h
      split at h <;> simp_all
  | send t e pl' w =>
      simp only [view] at h
      split at h
      · rename_i ht
        obtain ⟨rfl, rfl, rfl⟩ : e = d ∧ pl' = pl ∧ w = v := by
          simpa using h
        rw [ht]
      · simp_all

/-- The tag an extended atom needs on the action behind it. -/
def tagOf (hash : Preimage → Commitment) (held : List Preimage) :
    XAtom P Preimage Commitment → Option (Tag P Preimage)
  | .settled _ => none
  | .commit _ _ v claim => (resolve hash held v).map fun x => ⟨claim, x⟩
  | .commitSent _ _ claim x => some ⟨claim, x⟩

/-- Tag a base run so that its observer-visible actions carry the
extended atoms in order. -/
def relabel (hash : Preimage → Commitment) (held : List Preimage) (o : P) :
    Config P → List (Act P) → List (XAtom P Preimage Commitment) →
      List (XAct P Preimage)
  | _, [], _ => []
  | c, act :: tr, atoms =>
      match view o c act with
      | none => (act, none) :: relabel hash held o (apply c act) tr atoms
      | some _ =>
          match atoms with
          | [] => (act, none) :: relabel hash held o (apply c act) tr []
          | a :: rest => (act, tagOf hash held a) :: relabel hash held o (apply c act) tr rest

omit [DecidableEq Preimage] in
theorem erase_relabel (hash : Preimage → Commitment) (held : List Preimage) (o : P) :
    ∀ (c : Config P) (tr : List (Act P)) (atoms : List (XAtom P Preimage Commitment)),
      erase (relabel hash held o c tr atoms) = tr
  | _, [], _ => rfl
  | c, act :: tr, atoms => by
      cases hv : view o c act with
      | none =>
          simp only [relabel, hv, erase_cons, erase_relabel hash held o (apply c act) tr atoms]
      | some a =>
          cases atoms with
          | nil => simp only [relabel, hv, erase_cons, erase_relabel hash held o (apply c act) tr []]
          | cons b rest =>
              simp only [relabel, hv, erase_cons, erase_relabel hash held o (apply c act) tr rest]

omit [DecidableEq Preimage] in
/-- A base run whose evidence is the compiled evidence of resolved
atoms relabels to a tagged run carrying exactly those atoms. -/
theorem relabel_spec (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    (o : P) (held : List Preimage) :
    ∀ (c : Config P) (tr : List (Act P)) (atoms : List (XAtom P Preimage Commitment)),
      (∀ a ∈ atoms, resolvedAtom hash held a = true) →
      evidence o c tr = atoms.map (compileAtom hash hidden held) →
      Tagged hidden (relabel hash held o c tr atoms) ∧
        xevidence hash o c (relabel hash held o c tr atoms) = atoms
  | _, [], atoms, _, hev => by
      have : atoms = [] := (List.map_eq_nil_iff.mp hev.symm)
      subst this
      exact ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | c, act :: tr, atoms, hres, hev => by
      change (view o c act).toList ++ evidence o (apply c act) tr
        = atoms.map (compileAtom hash hidden held) at hev
      cases hv : view o c act with
      | none =>
          rw [hv] at hev
          simp only [Option.toList_none, List.nil_append] at hev
          obtain ⟨ht, hx⟩ := relabel_spec hash hidden o held (apply c act) tr atoms hres hev
          refine ⟨?_, ?_⟩
          · intro p hp
            simp only [relabel, hv] at hp
            rcases List.mem_cons.mp hp with rfl | hp
            · trivial
            · exact ht p hp
          · simp only [relabel, hv, xevidence, xview, Option.map_none, Option.toList_none,
              List.nil_append, hx]
      | some b =>
          rw [hv] at hev
          simp only [Option.toList_some, List.singleton_append] at hev
          cases atoms with
          | nil => simp at hev
          | cons a rest =>
              simp only [List.map_cons, List.cons.injEq] at hev
              obtain ⟨hb, hev⟩ := hev
              have hres' : ∀ a ∈ rest, resolvedAtom hash held a = true :=
                fun a ha => hres a (List.mem_cons_of_mem _ ha)
              obtain ⟨ht, hx⟩ := relabel_spec hash hidden o held (apply c act) tr rest hres' hev
              have hhead : WellTagged hidden (act, tagOf hash held a) ∧
                  xview hash o c (act, tagOf hash held a) = some a := by
                cases a with
                | settled a' =>
                    subst hb
                    exact ⟨trivial, by simp [tagOf, xview, hv]⟩
                | commit s pl v claim =>
                    subst hb
                    have hact := view_report hv
                    subst hact
                    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
                      (hres _ List.mem_cons_self)
                    have hcut : resolvedCut hash hidden held v = hiddenCut hidden x := by
                      simp [resolvedCut, hx]
                    have htag : tagOf hash held (XAtom.commit s pl v claim) = some ⟨claim, x⟩ := by
                      simp [tagOf, hx]
                    refine ⟨?_, ?_⟩
                    · rw [htag]
                      show cjoin claim (resolvedCut hash hidden held v)
                        = cjoin claim (hiddenCut hidden x)
                      rw [hcut]
                    · rw [htag]
                      simp [xview, (resolve_spec hx).2]
                | commitSent d pl claim x =>
                    subst hb
                    have hact := view_sent hv
                    subst hact
                    exact ⟨rfl, by simp [tagOf, xview]⟩
              refine ⟨?_, ?_⟩
              · intro p hp
                simp only [relabel, hv] at hp
                rcases List.mem_cons.mp hp with rfl | hp
                · exact hhead.1
                · exact ht p hp
              · simp only [relabel, hv, xevidence, hhead.2, Option.toList_some,
                  List.singleton_append, hx]

variable {hash : Preimage → Commitment} {hidden : Preimage → Option (Cut P)}
  {o : P} {E : XEvidence P Preimage Commitment}

omit [DecidableEq Preimage] in
/-- Under resolution, binding lands the erased run in the base fiber
of the compiled evidence. -/
theorem erase_mem_fib (hres : Resolved hash E) {r : XRun P Preimage}
    (hr : r ∈ XFib hash hidden o E)
    (hb : List.Forall₂ (Bound hash hidden E.held) E.atoms (evidence o (init P) (erase r.acts))) :
    erase r.acts ∈ Fib o (compile hash hidden E) :=
  ⟨hr.1, (map_eq_of_bound hres hb).symm⟩

omit [DecidableEq Preimage] in
/-- Under resolution, every base witness of the compiled evidence
lifts. -/
theorem relabel_mem (hres : Resolved hash E) {tr : List (Act P)}
    (htr : tr ∈ Fib o (compile hash hidden E)) :
    (⟨relabel hash E.held o (init P) tr E.atoms, E.held⟩ : XRun P Preimage)
        ∈ XFib hash hidden o E ∧
      erase (relabel hash E.held o (init P) tr E.atoms) = tr := by
  have hspec := relabel_spec hash hidden o E.held (init P) tr E.atoms hres htr.2
  have herase := erase_relabel hash E.held o (init P) tr E.atoms
  exact ⟨⟨by rw [herase]; exact htr.1, hspec.1, hspec.2, rfl⟩, herase⟩

omit [DecidableEq Preimage] in
/-- Erasure is onto the compiled base fiber under resolution. -/
theorem erase_surjective (hres : Resolved hash E) :
    ∀ tr ∈ Fib o (compile hash hidden E), ∃ r ∈ XFib hash hidden o E, erase r.acts = tr :=
  fun _ htr => ⟨_, (relabel_mem hres htr).1, (relabel_mem hres htr).2⟩

/-- Under resolution, the least closed floor of the compiled evidence
at an extended witness is attained by a same-skeleton extended run, or
the artifact is returned. -/
def resolvedAttained [Fintype P] (hres : Resolved hash E) {r : XRun P Preimage}
    (hr : r ∈ XFib hash hidden o E) :
    Outcome
      (∃ r' ∈ XFib hash hidden o E, SameSkeleton (erase r.acts) (erase r'.acts) ∧
        (runOn (init P) (erase r'.acts)).delivered
          = leastFloor o (compile hash hidden E) (runOn (init P) (erase r.acts)))
      (Artifact P hash) :=
  match refine hr with
  | .bad art => .bad art
  | .ok hb => .ok (by
      obtain ⟨tr', htr', hsk, hdel, -⟩ := leastFloor_attained (erase_mem_fib hres hr hb)
      obtain ⟨hmem, herase⟩ := relabel_mem hres htr'
      refine ⟨_, hmem, ?_, ?_⟩
      · rw [herase]; exact hsk
      · rw [herase]; exact hdel)

end Lifting

/-! ## Invariance, reveal, and conservativity

The compiled evidence reads the hash and the decoder only on the
retained bytes and the observer's own payloads. A later reveal can
only raise the compiled thresholds and the least closed floor.
Commitment-free evidence compiles to itself and its extended fiber
erases onto the base fiber. -/

section Invariance

variable {P : Type*} [DecidableEq P]
variable {Preimage Commitment : Type*} [DecidableEq Preimage]
  [DecidableEq Commitment]

omit [DecidableEq P] [DecidableEq Preimage] in
/-- The compiled evidence is invariant under any change of the hash
and the decoder outside the known preimages. -/
theorem compile_congr {hash hash' : Preimage → Commitment}
    {hidden hidden' : Preimage → Option (Cut P)} {E : XEvidence P Preimage Commitment}
    (h : ∀ x ∈ known E, hash x = hash' x ∧ hidden x = hidden' x) :
    compile hash hidden E = compile hash' hidden' E := by
  unfold compile
  apply List.map_congr_left
  intro a ha
  cases a with
  | settled a => rfl
  | commit s pl v claim =>
      have hres : resolve hash E.held v = resolve hash' E.held v :=
        resolve_congr (fun x hx => (h x (List.mem_append_left _ hx)).1) v
      simp only [compileAtom, resolvedCut, ← hres]
      cases hx : resolve hash E.held v with
      | none => rfl
      | some x =>
          simp only [hiddenCut, (h x (List.mem_append_left _ (resolve_spec hx).1)).2]
  | commitSent d pl claim x =>
      have hx : x ∈ known E :=
        List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, ha, rfl⟩)
      simp only [compileAtom, hiddenCut, (h x hx).2]

omit [DecidableEq P] [DecidableEq Preimage] in
/-- A later reveal dominates: every compiled threshold can only
rise. -/
theorem compile_reveal (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    (E : XEvidence P Preimage Commitment) (more : List Preimage) :
    List.Forall₂ Dominates (compile hash hidden E)
      (compile hash hidden ⟨E.atoms, E.held ++ more⟩) := by
  unfold compile
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun a _ => ?_
  cases a with
  | settled a => exact .refl a
  | commit s pl v claim =>
      simp only [compileAtom, resolvedCut]
      cases hx : resolve hash E.held v with
      | none =>
          exact .report s pl _ _ (cjoin_le (le_cjoin_left _ _)
            (le_trans (czero_le _) (le_cjoin_right _ _)))
      | some x =>
          rw [resolve_append hx]
          exact .refl _
  | commitSent d pl claim x => exact .refl _

omit [DecidableEq Preimage] in
/-- A later reveal never lowers the least closed floor. -/
theorem leastFloor_reveal (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    {o : P} (E : XEvidence P Preimage Commitment) (more : List Preimage) (c : Config P)
    (hex : ∃ Q, ClosedFloor o (compile hash hidden ⟨E.atoms, E.held ++ more⟩) c Q) (s : P) :
    leastFloor o (compile hash hidden E) c s
      ≤ leastFloor o (compile hash hidden ⟨E.atoms, E.held ++ more⟩) c s :=
  leastFloor_le (closedFloor_weaken (compile_reveal hash hidden E more)
    (leastFloor_closedFloor hex)) s

/-- Commitment-free evidence in the extended language. -/
def settled (E : List (Atom P)) : XEvidence P Preimage Commitment :=
  ⟨E.map .settled, []⟩

/-- An untagged run. -/
def untag (tr : List (Act P)) : List (XAct P Preimage) :=
  tr.map fun act => (act, none)

omit [DecidableEq P] [DecidableEq Preimage] in
theorem erase_untag (tr : List (Act P)) : erase (untag (Preimage := Preimage) tr) = tr := by
  simp only [erase, untag, List.map_map]
  exact List.map_id' tr

omit [DecidableEq P] [DecidableEq Preimage] in
theorem compile_settled (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    (E : List (Atom P)) : compile hash hidden (settled (Preimage := Preimage) (Commitment := Commitment) E) = E := by
  unfold compile settled
  simp only [List.map_map]
  exact List.map_id' E

theorem artifactOf_nil_held (hash : Preimage → Commitment) (o : P) :
    ∀ xtr : List (XAct P Preimage), artifactOf hash o [] xtr = none
  | [] => rfl
  | (act, tag) :: xtr => by
      cases tag with
      | none => cases act <;> simp [artifactOf, artifactOf_nil_held hash o xtr]
      | some t => cases act <;> simp [artifactOf, resolve_nil, artifactOf_nil_held hash o xtr]

omit [DecidableEq Preimage] [DecidableEq Commitment] in
theorem xevidence_untag (hash : Preimage → Commitment) (o : P) :
    ∀ (c : Config P) (tr : List (Act P)),
      xevidence hash o c (untag tr) = (evidence o c tr).map (XAtom.settled (Preimage := Preimage) (Commitment := Commitment))
  | _, [] => rfl
  | c, act :: tr => by
      show (xview hash o c (act, none)).toList ++ xevidence hash o (apply c act) (untag tr)
        = ((view o c act).toList ++ evidence o (apply c act) tr).map XAtom.settled
      rw [xevidence_untag hash o (apply c act) tr, List.map_append]
      simp only [xview]
      cases view o c act <;> rfl

/-- The extended fiber of commitment-free evidence erases into the
base fiber. -/
theorem settled_erase {hash : Preimage → Commitment} {hidden : Preimage → Option (Cut P)}
    {o : P} {E : List (Atom P)} {r : XRun P Preimage}
    (hr : r ∈ XFib hash hidden o (settled E)) : erase r.acts ∈ Fib o E := by
  have hb := bound hash hidden o [] (init P) r.acts hr.2.1 (artifactOf_nil_held hash o r.acts)
  rw [hr.2.2.1] at hb
  refine ⟨hr.1, ?_⟩
  have hmap := map_eq_of_bound (hash := hash) (hidden := hidden) (held := [])
    (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      rfl) hb
  rw [← hmap]
  exact compile_settled hash hidden E

omit [DecidableEq Preimage] [DecidableEq Commitment] in
/-- Every base fiber run lifts untagged into the extended fiber of
commitment-free evidence. -/
theorem settled_lift (hash : Preimage → Commitment) (hidden : Preimage → Option (Cut P))
    {o : P} {E : List (Atom P)} {tr : List (Act P)} (htr : tr ∈ Fib o E) :
    (⟨untag tr, []⟩ : XRun P Preimage) ∈ XFib hash hidden o (settled E) :=
  ⟨by rw [erase_untag]; exact htr.1,
   fun p hp => by
     obtain ⟨act, -, rfl⟩ := List.mem_map.mp hp
     trivial,
   by rw [xevidence_untag, htr.2]; rfl,
   rfl⟩

end Invariance

/-! ## The carriers

Two contents, one citing the author's opener and one decoding to
nothing; three hashes on them. The injective hash placing the citing
content under the observed value refutes unrestricted extraction. The
injective hash placing the blank content under it shows the semantic
forced cut is not a function of the evidence while the compiled row
is. The colliding hash shows the resolved row unsound against a
same-evidence run, and refinement returning the artifact. -/

section Carriers

/-- The two contents. -/
abbrev Content := Fin 2

/-- The content citing the author's opener. -/
def citing : Content := 0

/-- The content decoding to nothing. -/
def blank : Content := 1

/-- The kind's decoder. -/
def decoder : Content → Option (Cut Station) := fun x =>
  if x = citing then some (one author) else none

/-- The injective hash placing `citing` under value `0`. -/
def hashA : Content → Fin 2 := fun x => x

/-- The injective hash placing `blank` under value `0`. -/
def hashB : Content → Fin 2 := fun x => if x = citing then 1 else 0

/-- The colliding hash: both contents under value `0`. -/
def hashC : Content → Fin 2 := fun _ => 0

/-- The opaque evidence: one delivery-plane commitment from the
reporter under value `0` with an empty public claim, nothing
retained. -/
def opaqueE : XEvidence Station Content (Fin 2) :=
  ⟨[.commit reporter .delivery 0 (czero Station)], []⟩

/-- The resolved evidence: the same atom with `citing` retained. -/
def resolvedE : XEvidence Station Content (Fin 2) :=
  ⟨[.commit reporter .delivery 0 (czero Station)], [citing]⟩

/-- The run committing to `citing`: the reporter delivers the author's
opener, then commits. -/
def citingRun : XRun Station Content :=
  ⟨[(.mint author, none), (.receive reporter author 1, none),
    (.deliver reporter author 1, none),
    (.send reporter obs .delivery (one author), some ⟨czero Station, citing⟩),
    (.recv obs reporter .delivery (one author), some ⟨czero Station, citing⟩)],
   []⟩

/-- The run committing to `blank`: nothing delivered anywhere. -/
def blankRun (held : List Content) : XRun Station Content :=
  ⟨[(.send reporter obs .delivery (czero Station), some ⟨czero Station, blank⟩),
    (.recv obs reporter .delivery (czero Station), some ⟨czero Station, blank⟩)],
   held⟩

/-- The base run behind the compiled opaque evidence. -/
def plainRun : List (Act Station) :=
  [.send reporter obs .delivery (czero Station),
   .recv obs reporter .delivery (czero Station)]

theorem citingRun_carries : citingRun ∈ XFib hashA decoder obs opaqueE :=
  ⟨by decide, by decide, by decide, rfl⟩

/-- Under the injective hash every extended run with the opaque
evidence forces the author's opener at the reporter: the value has one
preimage, its content cites the opener, and the send door read the
reporter's delivery cut. -/
theorem opaque_forced :
    ∀ r ∈ XFib hashA decoder obs opaqueE,
      1 ≤ (runOn (init Station) (erase r.acts)).delivered reporter author := by
  intro r hr
  obtain ⟨y, hy, hle⟩ := commit_bounds_plane hr
    (show XAtom.commit reporter .delivery 0 (czero Station) ∈ opaqueE.atoms from
      List.mem_singleton.mpr rfl)
  have key : ∀ y : Content, hashA y = 0 → y = citing := by decide
  have hy0 := key y hy
  subst hy0
  have := hle author
  simpa [cjoin, czero, hiddenCut, decoder, one, planeCut] using this

theorem plainRun_carries : plainRun ∈ Fib obs (compile hashA decoder opaqueE) :=
  ⟨by decide, by decide⟩

theorem plainRun_omits :
    (runOn (init Station) plainRun).delivered reporter author = 0 := by
  decide

theorem hashA_collision_free : IsEmpty (Collision hashA) :=
  ⟨fun coll => coll.inputs_ne coll.outputs_eq⟩

/-- The no-go. The compiled fiber holds a run omitting the opener at
the reporter, no extended run with the evidence omits it, and no
collision exists: "a same-evidence counterrun or a collision" fails
for the cut outside the compiled row. -/
theorem unrestricted_extraction_fails :
    (∃ tr ∈ Fib obs (compile hashA decoder opaqueE),
        ¬ one author ≤ (runOn (init Station) tr).delivered reporter) ∧
      (¬ ∃ r ∈ XFib hashA decoder obs opaqueE,
        ¬ one author ≤ (runOn (init Station) (erase r.acts)).delivered reporter) ∧
      IsEmpty (Collision hashA) := by
  refine ⟨⟨plainRun, plainRun_carries, ?_⟩, ?_, hashA_collision_free⟩
  · intro h
    have := h author
    rw [plainRun_omits] at this
    exact absurd this (by decide)
  · rintro ⟨r, hr, hmiss⟩
    refine hmiss fun x => ?_
    by_cases hx : x = author
    · subst hx
      simpa [one] using opaque_forced r hr
    · simp [one, hx]

/-- Without resolution the base witness does not lift. -/
theorem plainRun_no_lift : ¬ ∃ r ∈ XFib hashA decoder obs opaqueE, erase r.acts = plainRun := by
  rintro ⟨r, hr, herase⟩
  have := opaque_forced r hr
  rw [herase, plainRun_omits] at this
  exact absurd this (by decide)

theorem blankRun_carries_hashB : blankRun [] ∈ XFib hashB decoder obs opaqueE :=
  ⟨by decide, by decide, by decide, rfl⟩

theorem blankRun_omits (held : List Content) :
    (runOn (init Station) (erase (blankRun held).acts)).delivered reporter author = 0 := by
  have h : (runOn (init Station) (erase (blankRun []).acts)).delivered reporter author = 0 := by
    decide
  exact h

/-- The two injective hashes agree on every known preimage, so the
compiled evidence is one list. -/
theorem compile_hashA_eq_hashB :
    compile hashA decoder opaqueE = compile hashB decoder opaqueE :=
  compile_congr fun x hx => absurd hx (by simp [known, opaqueE])

/-- The semantic forced cut at the reporter differs between the two
hashes while the compiled evidence does not: the compiled row is a
function of the evidence, the forced cut is not. -/
theorem forced_cut_not_evidence_function :
    (∀ r ∈ XFib hashA decoder obs opaqueE,
        1 ≤ (runOn (init Station) (erase r.acts)).delivered reporter author) ∧
      (∃ r ∈ XFib hashB decoder obs opaqueE,
        (runOn (init Station) (erase r.acts)).delivered reporter author = 0) :=
  ⟨opaque_forced, blankRun [], blankRun_carries_hashB, blankRun_omits []⟩

theorem resolvedE_resolved : Resolved hashC resolvedE := by decide

theorem blankRun_carries_hashC : blankRun [citing] ∈ XFib hashC decoder obs resolvedE :=
  ⟨by decide, by decide, by decide, rfl⟩

/-- Every closed floor of the compiled resolved evidence covers the
author's opener at the reporter. -/
theorem resolved_floor_covers (c : Config Station) (Q : Station → Cut Station)
    (hQ : ClosedFloor obs (compile hashC decoder resolvedE) c Q) :
    1 ≤ Q reporter author :=
  le_trans (by decide) (hQ.seeded reporter author)

/-- The resolved row is unsound against the blank run: a same-evidence
run whose actual payload is the colliding content. -/
theorem resolved_row_unsound :
    ¬ ClosedFloor obs (compile hashC decoder resolvedE)
      (runOn (init Station) (erase (blankRun [citing]).acts))
      (runOn (init Station) (erase (blankRun [citing]).acts)).delivered := fun h =>
  absurd (resolved_floor_covers _ _ h) (by rw [blankRun_omits]; decide)

/-- Refinement on the blank run returns the artifact. -/
theorem blankRun_artifact :
    ∃ art : Artifact Station hashC, refine blankRun_carries_hashC = .bad art := by
  cases h : refine blankRun_carries_hashC with
  | ok hb =>
      exact absurd (closedFloor_weaken (forall₂_dominates hb)
        (endpoint_closedFloor (E := evidence obs (init Station) (erase (blankRun [citing]).acts))
          ⟨blankRun_carries_hashC.1, rfl⟩)) resolved_row_unsound
  | bad art => exact ⟨art, rfl⟩

/-- The artifact's content on this carrier. -/
def hashC_collision : Collision hashC := ⟨citing, blank, by decide, rfl⟩

end Carriers

end CommitmentRealizability
end MinervaOrder

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.CommitmentRealizability.resolve_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.resolve_spec

/-- info: 'MinervaOrder.CommitmentRealizability.resolve_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.resolve_none

/-- info: 'MinervaOrder.CommitmentRealizability.resolve_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.resolve_nil

/-- info: 'MinervaOrder.CommitmentRealizability.resolve_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.resolve_append

/-- info: 'MinervaOrder.CommitmentRealizability.resolve_congr' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.resolve_congr

/-- info: 'MinervaOrder.CommitmentRealizability.erase_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.erase_cons

/-- info: 'MinervaOrder.CommitmentRealizability.forall₂_toList_append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.forall₂_toList_append

/-- info: 'MinervaOrder.CommitmentRealizability.forall₂_mem_left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.forall₂_mem_left

/-- info: 'MinervaOrder.CommitmentRealizability.faces' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.faces

/-- info: 'MinervaOrder.CommitmentRealizability.artifactOf_cons_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.artifactOf_cons_none

/-- info: 'MinervaOrder.CommitmentRealizability.bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.bound

/-- info: 'MinervaOrder.CommitmentRealizability.Bound.dominates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.Bound.dominates

/-- info: 'MinervaOrder.CommitmentRealizability.Bound.eq_of_resolved' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.Bound.eq_of_resolved

/-- info: 'MinervaOrder.CommitmentRealizability.forall₂_dominates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.forall₂_dominates

/-- info: 'MinervaOrder.CommitmentRealizability.map_eq_of_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.map_eq_of_bound

/-- info: 'MinervaOrder.CommitmentRealizability.foldJoin_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.foldJoin_mono

/-- info: 'MinervaOrder.CommitmentRealizability.reportRow_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.reportRow_mono

/-- info: 'MinervaOrder.CommitmentRealizability.closedFloor_weaken' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.closedFloor_weaken

/-- info: 'MinervaOrder.CommitmentRealizability.selfDelivered_faces' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.selfDelivered_faces

/-- info: 'MinervaOrder.CommitmentRealizability.endpoint_delivered_observer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.endpoint_delivered_observer

/-- info: 'MinervaOrder.CommitmentRealizability.commit_bounds_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.commit_bounds_plane

/-- info: 'MinervaOrder.CommitmentRealizability.view_sent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.view_sent

/-- info: 'MinervaOrder.CommitmentRealizability.erase_relabel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.erase_relabel

/-- info: 'MinervaOrder.CommitmentRealizability.relabel_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.relabel_spec

/-- info: 'MinervaOrder.CommitmentRealizability.erase_mem_fib' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.erase_mem_fib

/-- info: 'MinervaOrder.CommitmentRealizability.relabel_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.relabel_mem

/-- info: 'MinervaOrder.CommitmentRealizability.erase_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.erase_surjective

/-- info: 'MinervaOrder.CommitmentRealizability.compile_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.compile_congr

/-- info: 'MinervaOrder.CommitmentRealizability.compile_reveal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.compile_reveal

/-- info: 'MinervaOrder.CommitmentRealizability.leastFloor_reveal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.leastFloor_reveal

/-- info: 'MinervaOrder.CommitmentRealizability.erase_untag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.erase_untag

/-- info: 'MinervaOrder.CommitmentRealizability.compile_settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.compile_settled

/-- info: 'MinervaOrder.CommitmentRealizability.artifactOf_nil_held' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.artifactOf_nil_held

/-- info: 'MinervaOrder.CommitmentRealizability.xevidence_untag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.xevidence_untag

/-- info: 'MinervaOrder.CommitmentRealizability.settled_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.settled_erase

/-- info: 'MinervaOrder.CommitmentRealizability.settled_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.settled_lift

/-- info: 'MinervaOrder.CommitmentRealizability.citingRun_carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.citingRun_carries

/-- info: 'MinervaOrder.CommitmentRealizability.opaque_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.opaque_forced

/-- info: 'MinervaOrder.CommitmentRealizability.plainRun_carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.plainRun_carries

/-- info: 'MinervaOrder.CommitmentRealizability.plainRun_omits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.plainRun_omits

/-- info: 'MinervaOrder.CommitmentRealizability.hashA_collision_free' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.hashA_collision_free

/-- info: 'MinervaOrder.CommitmentRealizability.unrestricted_extraction_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.unrestricted_extraction_fails

/-- info: 'MinervaOrder.CommitmentRealizability.plainRun_no_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.plainRun_no_lift

/-- info: 'MinervaOrder.CommitmentRealizability.blankRun_carries_hashB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.blankRun_carries_hashB

/-- info: 'MinervaOrder.CommitmentRealizability.blankRun_omits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.blankRun_omits

/-- info: 'MinervaOrder.CommitmentRealizability.compile_hashA_eq_hashB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.compile_hashA_eq_hashB

/-- info: 'MinervaOrder.CommitmentRealizability.forced_cut_not_evidence_function' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.forced_cut_not_evidence_function

/-- info: 'MinervaOrder.CommitmentRealizability.resolvedE_resolved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.resolvedE_resolved

/-- info: 'MinervaOrder.CommitmentRealizability.blankRun_carries_hashC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.blankRun_carries_hashC

/-- info: 'MinervaOrder.CommitmentRealizability.resolved_floor_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.resolved_floor_covers

/-- info: 'MinervaOrder.CommitmentRealizability.resolved_row_unsound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.resolved_row_unsound

/-- info: 'MinervaOrder.CommitmentRealizability.blankRun_artifact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.blankRun_artifact

/-- info: 'MinervaOrder.CommitmentRealizability.bind' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.bind

/-- info: 'MinervaOrder.CommitmentRealizability.normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.normalize

/-- info: 'MinervaOrder.CommitmentRealizability.refine' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.refine

/-- info: 'MinervaOrder.CommitmentRealizability.floorOrArtifact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.floorOrArtifact

/-- info: 'MinervaOrder.CommitmentRealizability.leastFloorBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.leastFloorBelow

/-- info: 'MinervaOrder.CommitmentRealizability.resolvedAttained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.resolvedAttained

/-- info: 'MinervaOrder.CommitmentRealizability.hashC_collision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommitmentRealizability.hashC_collision
