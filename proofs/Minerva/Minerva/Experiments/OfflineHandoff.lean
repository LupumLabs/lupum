import Minerva.Experiments.OfflineRetention
import Mathlib.Data.Finset.Lattice.Union

/-! One sealed incarnation. Every entry is an accepted origin removal.
The command can omit its resolved targets. Retry and ingress therefore
ask different questions about the same ordinal. -/

namespace Minerva.Experiments.OfflineHandoff

open OfflineRetention

variable {Q R D : Type}

structure Decision (Q R D : Type) where
  request : Q
  receipt : R
  targets : Finset D

def Decision.retry (e : Decision Q R D) := (e.request, e.receipt)

def Decision.body (e : Decision Q R D) := (e.request, e.targets)

/-- Enough for retry and for applying the combined removals at one atomic
cut. There is no claim of per-record ingress validation in this type. -/
@[ext] structure Image (Q R D : Type) where
  journal : Window Q R
  removed : Finset D
  deriving DecidableEq

variable [DecidableEq D]

def image (width : Nat) (log : List (Decision Q R D)) : Image Q R D :=
  ⟨compact width (log.map Decision.retry), (log.map Decision.targets).toFinset.biUnion id⟩

def Image.commit (width : Nat) (s : Image Q R D) (e : Decision Q R D) : Image Q R D :=
  ⟨s.journal.commit width e.retry, s.removed ∪ e.targets⟩

theorem image_append (width : Nat) (log : List (Decision Q R D)) (e : Decision Q R D) :
    (image width log).commit width e = image width (log ++ [e]) := by
  simp [image, Image.commit, commit_compact, Finset.union_comm]

/-- No published removal disappears when its decision leaves the window. -/
theorem image_continuation (width : Nat) (log more : List (Decision Q R D)) :
    more.foldl (Image.commit width) (image width log) = image width (log ++ more) := by
  induction more generalizing log with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldl_cons, image_append, ih]
    simp

/-- Only a packet relative to the agreed base may omit old removals.
The base is a shared parameter, not additional bytes sent by the writer. -/
structure Packet (Q R : Type) (base : Finset D) where
  journal : Window Q R
  delta : Finset D
  disjoint : Disjoint delta base

def transfer (base : Finset D) (s : Image Q R D) : Packet Q R base :=
  ⟨s.journal, s.removed \ base, Finset.sdiff_disjoint⟩

def applyPacket {base : Finset D} (recovered : Finset D) (p : Packet Q R base) : Image Q R D :=
  ⟨p.journal, recovered ∪ p.delta⟩

def applyFull (recovered : Finset D) (s : Image Q R D) : Image Q R D :=
  ⟨s.journal, recovered ∪ s.removed⟩

/-- An arbitrary future cut records all births and removals delivered so far.
Every singleton birth is assumed to be a legal distinguishing probe. -/
def Image.visible (s : Image Q R D) (births removals : Finset D) : Finset D :=
  births \ (s.removed ∪ removals)

def Equivalent [DecidableEq Q] (a b : Image Q R D) : Prop :=
  (∀ i q, a.journal.lookup i q = b.journal.lookup i q) ∧
  ∀ births removals, a.visible births removals = b.visible births removals

theorem equivalent_iff [DecidableEq Q] [Nonempty Q] (a b : Image Q R D) :
    Equivalent a b ↔ a = b := by
  refine ⟨fun h => ?_, by rintro rfl; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  have journal := (lookup_ext a.journal b.journal).mp h.1
  have removed : a.removed = b.removed := by
    ext d
    have probe := congrArg (fun live => d ∈ live) (h.2 {d} ∅)
    apply not_iff_not.mp
    simpa [Image.visible] using probe
  exact Image.ext journal removed

/-- Exact criterion even if the recovered base differs from the one observed
at transfer. Only the shared removals were omitted from the packet. -/
theorem install_iff [DecidableEq Q] [Nonempty Q] (s : Image Q R D) (base recovered : Finset D) :
    Equivalent (applyPacket recovered (transfer base s)) (applyFull recovered s) ↔
      s.removed ∩ base ⊆ recovered := by
  rw [equivalent_iff]
  simp only [applyPacket, applyFull, transfer, Image.mk.injEq, true_and]
  constructor
  · intro same d selected
    obtain ⟨removed, covered⟩ := Finset.mem_inter.mp selected
    have mem := Finset.mem_union_right recovered removed
    rw [← same] at mem
    exact (Finset.mem_union.mp mem).resolve_right fun h => (Finset.mem_sdiff.mp h).2 covered
  · intro retains
    ext d
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have key : d ∈ s.removed → d ∈ base → d ∈ recovered :=
      fun removed known => retains (Finset.mem_inter.mpr ⟨removed, known⟩)
    grind

/-- The receiver lacks the omitted intersection. A uniform decoder for all
senders exists exactly when the complete base still holds. -/
theorem decoder_iff (base recovered : Finset D) :
    (∃ decode : Packet Unit Unit base → Image Unit Unit D,
      ∀ s, decode (transfer base s) = applyFull recovered s) ↔ base ⊆ recovered := by
  constructor
  · rintro ⟨decode, correct⟩ d known
    let empty : Image Unit Unit D := ⟨⟨1, []⟩, ∅⟩
    let hidden : Image Unit Unit D := ⟨⟨1, []⟩, {d}⟩
    have dropped : ({d} : Finset D) \ base = ∅ := by
      ext x
      by_cases same : x = d <;> simp [same, known]
    have collision : transfer base hidden = transfer base empty := by
      simp [transfer, hidden, empty, dropped]
    have equal := (correct hidden).symm.trans ((congrArg decode collision).trans (correct empty))
    have present : d ∈ (applyFull recovered hidden).removed := by simp [applyFull, hidden]
    rw [equal] at present
    simpa [applyFull, empty] using present
  · intro retained
    refine ⟨applyPacket recovered, fun s => ?_⟩
    apply (equivalent_iff _ _).mp
    exact (install_iff s base recovered).mpr (fun _ h => retained (Finset.mem_inter.mp h).2)

/-- Manifest lookup is scoped to the sealed writer. It checks the accepted
request and resolved targets even after client lookup has expired. -/
def included [DecidableEq Q] (log : List (Decision Q R D)) (index : Nat)
    (body : Q × Finset D) : Bool :=
  decide ((log[index]?).map Decision.body = some body)

theorem included_iff [DecidableEq Q] (a b : List (Decision Q R D)) :
    (∀ i body, included a i body = included b i body) ↔
      a.map Decision.body = b.map Decision.body := by
  constructor
  · intro same
    apply List.ext_getElem?
    intro i
    have answers := same i
    simp only [included, decide_eq_decide] at answers
    rw [List.getElem?_map, List.getElem?_map]
    cases x : a[i]?.map Decision.body with
    | some body => exact ((answers body).mp x).symm
    | none =>
      cases y : b[i]?.map Decision.body with
      | none => rfl
      | some body => exact x.symm.trans ((answers body).mpr y)
  · intro same i body
    simp only [included, ← List.getElem?_map, same]

/-- Every slot tests a different identity at its origin. The last command
removes the remaining identities. Its target set is absent from the receipt. -/
def sweep {n : Nat} (mask : Fin n → Bool) : List (Decision Unit Unit (Fin n)) :=
  let tests := List.ofFn fun i : Fin n =>
    (⟨(), (), if mask i then {i} else ∅⟩ : Decision Unit Unit (Fin n))
  tests ++ [⟨(), (), Finset.univ \ (image 0 tests).removed⟩]

theorem sweep_image {n : Nat} (mask : Fin n → Bool) :
    image 1 (sweep mask) = ⟨⟨n, [((), ())]⟩, Finset.univ⟩ := by
  unfold sweep
  dsimp only
  apply Image.ext
  · simp only [image, compact, List.map_append, List.map_cons, List.map_nil,
      List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel_right,
      List.drop_left]
    simp [Decision.retry]
  · rw [← image_append]
    change _ ∪ (Finset.univ \ _) = _
    simp only [image, Finset.union_sdiff_self_eq_union]
    ext
    simp

private theorem sweep_probe {n : Nat} (mask : Fin n → Bool) (i : Fin n) :
    included (sweep mask) i.val ((), {i}) = mask i := by
  unfold included sweep
  dsimp only
  rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos i.isLt]
  cases mask i <;> simp [Decision.body]

/-- Even given the entire post-installation image for free, exact sealed body
membership needs an additional bit per independent expired choice. -/
theorem manifest_lower_bound {n bits : Nat} (extra : (Fin n → Bool) → Fin bits → Bool)
    (read : Image Unit Unit (Fin n) → (Fin bits → Bool) → Fin n → Bool)
    (correct : ∀ mask i, read (image 1 (sweep mask)) (extra mask) i =
      included (sweep mask) i.val ((), {i})) : n ≤ bits := by
  have inj : Function.Injective extra := by
    intro a b same
    funext i
    have ha := correct a i
    have hb := correct b i
    rw [sweep_image, same, sweep_probe] at ha
    rw [sweep_image, sweep_probe] at hb
    exact ha.symm.trans hb
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective extra inj

end Minerva.Experiments.OfflineHandoff

/-- info: 'Minerva.Experiments.OfflineHandoff.image_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.image_append

/-- info: 'Minerva.Experiments.OfflineHandoff.image_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.image_continuation

/-- info: 'Minerva.Experiments.OfflineHandoff.equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.equivalent_iff

/-- info: 'Minerva.Experiments.OfflineHandoff.install_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.install_iff

/-- info: 'Minerva.Experiments.OfflineHandoff.decoder_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.decoder_iff

/-- info: 'Minerva.Experiments.OfflineHandoff.included_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.included_iff

/-- info: 'Minerva.Experiments.OfflineHandoff.sweep_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.sweep_image

/-- info: 'Minerva.Experiments.OfflineHandoff.manifest_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.manifest_lower_bound
