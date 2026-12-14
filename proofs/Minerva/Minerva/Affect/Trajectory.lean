import Minerva.Affect.OwnedOnce

/-!
# Trajectory answers for owned commands

This module mechanizes the trajectory answer object `A = T R` (slice T1).

* `Sig` is a signature of licensed primitives. Each action has a required live support and
  disjoint consumed and transferred subsets of it. The action is its own observable label.
* `Sig.run` is the step rule. An action runs when its support is live. It removes what it
  consumes or transfers and adds nothing. `Path S H K` is a word that the step rule takes from
  live set `H` to live set `K`. Composition is concatenation.
* `FaultPolicy` says which labels a fault strands. `returns` strands none: the report's fault
  returns the residual owners. `strands` strands a chosen subset of the live set: the label stays
  live, and no owner comes back for it. This is the shipped store.
* `T S P Y H` has four outcomes: normal (payload at the residual grade), refuse, fault (per
  policy), diverge. `T.pure`, `T.bind` and the three monad laws hold for every policy.
  `T.frame` lifts an outcome by a disjoint frame. It keeps the events, and the frame labels stay
  held (`frame_held`). It agrees with the unit and with bind (`frame_pure`, `frame_bind`). A frame
  by the empty footprint is the identity after the right unitor (`frame_empty`), and two frames
  compose to one frame after the associator (`frame_frame`).

Accounting. `Path.partition` and `Path.prefix_partition` are two separate inductions on the step
rule. `T.accounting` partitions `H` into held, stranded, transferred and consumed labels for
every element of `T`. Each statement is a property of the answer element (audit E1).
`closed_output_disposes`: with closed output and no transfer, every normal element consumes each
label of its footprint.

Register Q89. The monad laws do not depend on the policy. A frame is exact when the policy is
`FrameStable`. `strands` is frame stable. A policy that strands every live label at a fault
(`strandsAll`) is not, and its faults hold no owner (`strandsAll_holds_nothing`). The class of a
stranded label is the fourth class of `T.accounting`: live, not held, not consumed, not
transferred.

Pins. `cap_cmd_equiv` and `cap_to_unit_empty`: with a constant answer object there are exactly
two commands from `Cap r`, and both drop `r`. `no_silent_normal`: every normal element of
`T ud P (Closed Lab) {r}` disposes `r`. `audit_counts` reproduces the auditor's bound-3 counts
(27, 6, 0, 12). `no_reified_answer` is Prop 10. `force_eq_discard_ne` separates two suspensions
with equal force and unequal discard, for every answer object.

Instantiation. `TO S P R` is `T` pointwise over the worlds of a pure context. The `OwnedOnce`
statements `up6`, `force_beta`, `discard_beta` and `additive_eta` take `TO S P R` as the answer
object without change (examples at the end).

Non-claims. No execution theorem. No world transport of the signature: the
signature is constant over worlds. No allocation: `Sig` has no mint (register Q95, see
`MintSig` in `Minerva.Affect.TrajectoryMint` for the extension and its frame side condition).
-/

namespace Minerva.Affect.Trajectory

open CategoryTheory
open Minerva.Affect.OwnedOnce

universe u

variable {L : Type u}

/-! ## Signatures, paths and the step rule -/

/-- A signature of licensed primitives. Each action has a required live support, and disjoint
consumed and transferred subsets of it. The action is its own observable label. -/
structure Sig (L : Type u) : Type (u + 1) where
  /-- The licensed actions. -/
  Act : Type u
  /-- The labels that must be live. -/
  req : Act → Finset L
  /-- The labels that the action consumes. -/
  consume : Act → Finset L
  /-- The labels that the action transfers. -/
  transfer : Act → Finset L
  disjoint : ∀ a, Disjoint (consume a) (transfer a)
  consume_sub : ∀ a, consume a ⊆ req a
  transfer_sub : ∀ a, transfer a ⊆ req a

/-- `H` is the disjoint union of `A`, `B` and `C`, label by label. -/
structure Partition3 (H A B C : Finset L) : Prop where
  cover : ∀ l, l ∈ H ↔ l ∈ A ∨ l ∈ B ∨ l ∈ C
  ab : ∀ l, l ∈ A → l ∉ B
  ac : ∀ l, l ∈ A → l ∉ C
  bc : ∀ l, l ∈ B → l ∉ C

/-- `H` is the disjoint union of `A`, `B`, `C` and `D`, label by label. -/
structure Partition4 (H A B C D : Finset L) : Prop where
  cover : ∀ l, l ∈ H ↔ l ∈ A ∨ l ∈ B ∨ l ∈ C ∨ l ∈ D
  ab : ∀ l, l ∈ A → l ∉ B
  ac : ∀ l, l ∈ A → l ∉ C
  ad : ∀ l, l ∈ A → l ∉ D
  bc : ∀ l, l ∈ B → l ∉ C
  bd : ∀ l, l ∈ B → l ∉ D
  cd : ∀ l, l ∈ C → l ∉ D

variable [DecidableEq L]

namespace Sig

variable (S : Sig L)

/-- The labels that an action removes from the live set. -/
def drop (a : S.Act) : Finset L := S.consume a ∪ S.transfer a

theorem drop_sub (a : S.Act) : S.drop a ⊆ S.req a :=
  Finset.union_subset (S.consume_sub a) (S.transfer_sub a)

/-- The step rule. An action runs when its support is live. It removes what it consumes or
transfers and adds nothing. -/
def run : Finset L → List S.Act → Option (Finset L)
  | H, [] => some H
  | H, a :: w => if S.req a ⊆ H then run (H \ S.drop a) w else none

/-- The labels that a word consumes. -/
def consumedOf (w : List S.Act) : Finset L := w.foldr (fun a D => S.consume a ∪ D) ∅

/-- The labels that a word transfers. -/
def transferredOf (w : List S.Act) : Finset L := w.foldr (fun a X => S.transfer a ∪ X) ∅

theorem run_append (H : Finset L) (w v : List S.Act) :
    S.run H (w ++ v) = (S.run H w).bind (fun K => S.run K v) := by
  induction w generalizing H with
  | nil => rfl
  | cons a w ih =>
    by_cases hr : S.req a ⊆ H
    · simp only [List.cons_append, run, if_pos hr, ih]
    · simp only [List.cons_append, run, if_neg hr, Option.bind_none]

theorem run_sub {H K : Finset L} {w : List S.Act} (h : S.run H w = some K) : K ⊆ H := by
  induction w generalizing H with
  | nil =>
    simp only [run, Option.some.injEq] at h
    exact h ▸ Finset.Subset.refl _
  | cons a w ih =>
    simp only [run] at h
    split_ifs at h
    exact (ih h).trans Finset.sdiff_subset

theorem run_frame {H K F : Finset L} {w : List S.Act} (hd : Disjoint H F)
    (h : S.run H w = some K) : S.run (H ∪ F) w = some (K ∪ F) := by
  induction w generalizing H with
  | nil =>
    simp only [run, Option.some.injEq] at h ⊢
    rw [h]
  | cons a w ih =>
    simp only [run] at h ⊢
    split_ifs at h with hr
    rw [if_pos (hr.trans Finset.subset_union_left)]
    have he : (H ∪ F) \ S.drop a = H \ S.drop a ∪ F := by
      ext l
      have h1 : l ∈ S.drop a → l ∈ H := fun hl => hr (S.drop_sub a hl)
      have h2 : l ∈ H → l ∉ F := fun hl => Finset.disjoint_left.mp hd hl
      simp only [Finset.mem_sdiff, Finset.mem_union]
      grind
    rw [he]
    exact ih (Finset.disjoint_left.mpr fun l hl =>
      Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hl).1) h

theorem consumedOf_cons (a : S.Act) (w : List S.Act) :
    S.consumedOf (a :: w) = S.consume a ∪ S.consumedOf w := rfl

theorem transferredOf_cons (a : S.Act) (w : List S.Act) :
    S.transferredOf (a :: w) = S.transfer a ∪ S.transferredOf w := rfl

theorem mem_consumedOf {l : L} {w : List S.Act} :
    l ∈ S.consumedOf w ↔ ∃ a ∈ w, l ∈ S.consume a := by
  induction w with
  | nil => simp [consumedOf]
  | cons a w ih => simp [consumedOf_cons, ih]

theorem mem_transferredOf {l : L} {w : List S.Act} :
    l ∈ S.transferredOf w ↔ ∃ a ∈ w, l ∈ S.transfer a := by
  induction w with
  | nil => simp [transferredOf]
  | cons a w ih => simp [transferredOf_cons, ih]

end Sig

/-- A path from live set `H` to live set `K`: a word that the step rule runs from `H` to `K`. -/
abbrev Path (S : Sig L) (H K : Finset L) : Type u := {w : List S.Act // S.run H w = some K}

variable {S : Sig L}

/-- The empty path. -/
def Path.nil (H : Finset L) : Path S H H := ⟨[], rfl⟩

/-- Composition of paths is concatenation. -/
def Path.comp {H K J : Finset L} (τ : Path S H K) (σ : Path S K J) : Path S H J :=
  ⟨τ.1 ++ σ.1, by rw [S.run_append, τ.2]; exact σ.2⟩

/-- Extension of a path by an enabled action. -/
def Path.cons {H K : Finset L} (a : S.Act) (h : S.req a ⊆ H) (p : Path S (H \ S.drop a) K) :
    Path S H K :=
  ⟨a :: p.1, by simp only [Sig.run, if_pos h]; exact p.2⟩

/-- A path lifted by a disjoint frame. It has the same actions. -/
def Path.lift {H K F : Finset L} (τ : Path S H K) (hd : Disjoint H F) :
    Path S (H ∪ F) (K ∪ F) :=
  ⟨τ.1, S.run_frame hd τ.2⟩

theorem Path.nil_comp {H K : Finset L} (τ : Path S H K) : (Path.nil H).comp τ = τ :=
  Subtype.ext (List.nil_append _)

theorem Path.comp_nil {H K : Finset L} (τ : Path S H K) : τ.comp (Path.nil K) = τ :=
  Subtype.ext (List.append_nil _)

theorem Path.comp_assoc {H K J I : Finset L} (τ : Path S H K) (σ : Path S K J)
    (ρ : Path S J I) : (τ.comp σ).comp ρ = τ.comp (σ.comp ρ) :=
  Subtype.ext (List.append_assoc _ _ _)

/-! ## Accounting on paths -/

/-- Terminal form, by induction on the step rule from the front: the live, transferred and
consumed labels of a path partition its start. -/
theorem Path.partition {H K : Finset L} (τ : Path S H K) :
    Partition3 H K (S.transferredOf τ.1) (S.consumedOf τ.1) := by
  obtain ⟨w, hw⟩ := τ
  induction w generalizing H with
  | nil =>
    simp only [Sig.run, Option.some.injEq] at hw
    subst hw
    exact ⟨fun l => by simp [Sig.transferredOf, Sig.consumedOf], fun l _ => by
      simp [Sig.transferredOf], fun l _ => by simp [Sig.consumedOf], fun l _ => by
      simp [Sig.consumedOf]⟩
  | cons a w ih =>
    simp only [Sig.run] at hw
    split_ifs at hw with hr
    have hP := ih hw
    simp only [Sig.transferredOf_cons, Sig.consumedOf_cons]
    refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩ <;>
    · have h1 := hP.cover l
      have h2 := hP.ab l
      have h3 := hP.ac l
      have h4 := hP.bc l
      have h5 : l ∈ S.consume a → l ∈ H := fun h => hr (S.consume_sub a h)
      have h6 : l ∈ S.transfer a → l ∈ H := fun h => hr (S.transfer_sub a h)
      have h7 : l ∈ S.consume a → l ∉ S.transfer a := fun h =>
        Finset.disjoint_left.mp (S.disjoint a) h
      simp only [Sig.drop, Finset.mem_sdiff, Finset.mem_union] at h1 ⊢
      grind

/-- One enabled step keeps the ledger a partition. -/
theorem Partition3.step {H K X D : Finset L} {a : S.Act} (hP : Partition3 H K X D)
    (ha : S.req a ⊆ K) :
    Partition3 H (K \ S.drop a) (X ∪ S.transfer a) (D ∪ S.consume a) := by
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩ <;>
  · have h1 := hP.cover l
    have h2 := hP.ab l
    have h3 := hP.ac l
    have h4 := hP.bc l
    have h5 : l ∈ S.consume a → l ∈ K := fun h => ha (S.consume_sub a h)
    have h6 : l ∈ S.transfer a → l ∈ K := fun h => ha (S.transfer_sub a h)
    have h7 : l ∈ S.consume a → l ∉ S.transfer a := fun h =>
      Finset.disjoint_left.mp (S.disjoint a) h
    simp only [Sig.drop, Finset.mem_sdiff, Finset.mem_union]
    grind

theorem Sig.consumedOf_append (w v : List S.Act) :
    S.consumedOf (w ++ v) = S.consumedOf w ∪ S.consumedOf v := by
  ext l
  simp only [Sig.mem_consumedOf, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨a, ha | ha, hl⟩
    · exact Or.inl ⟨a, ha, hl⟩
    · exact Or.inr ⟨a, ha, hl⟩
  · rintro (⟨a, ha, hl⟩ | ⟨a, ha, hl⟩)
    · exact ⟨a, Or.inl ha, hl⟩
    · exact ⟨a, Or.inr ha, hl⟩

theorem Sig.transferredOf_append (w v : List S.Act) :
    S.transferredOf (w ++ v) = S.transferredOf w ∪ S.transferredOf v := by
  ext l
  simp only [Sig.mem_transferredOf, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨a, ha | ha, hl⟩
    · exact Or.inl ⟨a, ha, hl⟩
    · exact Or.inr ⟨a, ha, hl⟩
  · rintro (⟨a, ha, hl⟩ | ⟨a, ha, hl⟩)
    · exact ⟨a, Or.inl ha, hl⟩
    · exact ⟨a, Or.inr ha, hl⟩

/-- Prefix form, by induction on the step rule from the back: after every prefix
of a path the ledger partitions the start. It does not use `Path.partition`. -/
theorem Path.prefix_partition {H K : Finset L} (τ : Path S H K) (w₁ w₂ : List S.Act)
    (h : τ.1 = w₁ ++ w₂) : ∃ K₁, S.run H w₁ = some K₁ ∧
      Partition3 H K₁ (S.transferredOf w₁) (S.consumedOf w₁) := by
  obtain ⟨w, hw⟩ := τ
  simp only at h
  subst h
  induction w₁ using List.reverseRecOn generalizing w₂ with
  | nil =>
    refine ⟨H, rfl, fun l => by simp [Sig.transferredOf, Sig.consumedOf], fun l _ => by
      simp [Sig.transferredOf], fun l _ => by simp [Sig.consumedOf], fun l _ => by
      simp [Sig.consumedOf]⟩
  | append_singleton w₁ a ih =>
    rw [List.append_assoc, List.singleton_append] at hw
    obtain ⟨K₁, h₁, hP⟩ := ih (a :: w₂) hw
    rw [S.run_append, h₁] at hw
    simp only [Option.bind_some, Sig.run] at hw
    split_ifs at hw with hr
    refine ⟨K₁ \ S.drop a, ?_, ?_⟩
    · rw [S.run_append, h₁]
      simp only [Option.bind_some, Sig.run, if_pos hr]
    · rw [Sig.transferredOf_append, Sig.consumedOf_append]
      have hs := hP.step hr
      simpa [Sig.transferredOf, Sig.consumedOf] using hs

/-- No reuse: a later action never needs a label that an earlier prefix removed. -/
theorem Path.no_reuse {H K : Finset L} (τ : Path S H K) (w₁ w₂ : List S.Act) (a : S.Act)
    (h : τ.1 = w₁ ++ a :: w₂) (l : L) (hl : l ∈ S.req a) :
    l ∉ S.transferredOf w₁ ∧ l ∉ S.consumedOf w₁ := by
  obtain ⟨K₁, h₁, hP⟩ := τ.prefix_partition w₁ (a :: w₂) h
  have hw := τ.2
  rw [h, S.run_append, h₁] at hw
  simp only [Option.bind_some, Sig.run] at hw
  split_ifs at hw with hr
  exact ⟨hP.ab l (hr hl), hP.ac l (hr hl)⟩

/-! ## Fault policies and the trajectory answer -/

/-- A fault policy: the stranded sets `X` that a fault at live set `K` admits. -/
structure FaultPolicy (L : Type u) : Type u where
  /-- The admitted stranded sets. -/
  admits : Finset L → Finset L → Prop
  sub : ∀ K X, admits K X → X ⊆ K

/-- The report's policy: a fault strands nothing and returns the residual owners. -/
def returns : FaultPolicy L where
  admits _ X := X = ∅
  sub _ _ h := h ▸ Finset.empty_subset _

/-- The shipped store's policy: a fault strands a subset of the live labels. A stranded label
stays live, and no owner comes back for it. -/
def strands : FaultPolicy L where
  admits K X := X ⊆ K
  sub _ _ h := h

/-- A policy is frame stable when a disjoint frame keeps every admitted stranded set admitted. -/
def FrameStable (P : FaultPolicy L) : Prop :=
  ∀ K X F : Finset L, P.admits K X → Disjoint K F → P.admits (K ∪ F) X

theorem returns_frameStable : FrameStable (returns : FaultPolicy L) := fun _ _ _ h _ => h

theorem strands_frameStable : FrameStable (strands : FaultPolicy L) :=
  fun _ _ _ h _ => h.trans Finset.subset_union_left

/-- The answer object `T Y H`: a path from `H` and an exit. A normal exit carries a payload at
the residual grade. A fault strands the labels that the policy admits. -/
inductive T (S : Sig L) (P : FaultPolicy L) (Y : Fam L) (H : Finset L) : Type u
  | normal (K : Finset L) (τ : Path S H K) (y : Y K)
  | refuse (K : Finset L) (τ : Path S H K)
  | fault (K X : Finset L) (hX : P.admits K X) (τ : Path S H K)
  | diverge (K : Finset L) (τ : Path S H K)

namespace T

variable {P : FaultPolicy L} {X Y Z : Fam L} {H : Finset L}

/-- The actions of the path, in order. -/
def path : T S P Y H → List S.Act
  | normal _ τ _ => τ.1
  | refuse _ τ => τ.1
  | fault _ _ _ τ => τ.1
  | diverge _ τ => τ.1

/-- The live labels at the end of the path. -/
def residual : T S P Y H → Finset L
  | normal K _ _ => K
  | refuse K _ => K
  | fault K _ _ _ => K
  | diverge K _ => K

/-- The labels that a fault strands. -/
def stranded : T S P Y H → Finset L
  | fault _ X _ _ => X
  | _ => ∅

/-- The labels whose owners are still held: returned at an exit, or held while diverging. -/
def held (t : T S P Y H) : Finset L := t.residual \ t.stranded

/-- The element is a normal exit. -/
def isNormal : T S P Y H → Bool
  | normal _ _ _ => true
  | _ => false

/-- The residual live labels lie in the footprint. -/
theorem residual_sub (t : T S P Y H) : t.residual ⊆ H := by
  cases t with
  | normal _ τ _ => exact S.run_sub τ.2
  | refuse _ τ => exact S.run_sub τ.2
  | fault _ _ _ τ => exact S.run_sub τ.2
  | diverge _ τ => exact S.run_sub τ.2

/-- The unit: the empty path and a normal exit. -/
def pure (y : Y H) : T S P Y H := normal H (Path.nil H) y

/-- Prefix an element by a path. -/
def after {K : Finset L} (τ : Path S H K) : T S P Y K → T S P Y H
  | normal J σ y => normal J (τ.comp σ) y
  | refuse J σ => refuse J (τ.comp σ)
  | fault J X' h σ => fault J X' h (τ.comp σ)
  | diverge J σ => diverge J (τ.comp σ)

/-- Bind: run the continuation after a normal exit; keep every other exit. -/
def bind : T S P Y H → (∀ K, Y K → T S P Z K) → T S P Z H
  | normal K τ y, k => (k K y).after τ
  | refuse K τ, _ => refuse K τ
  | fault K X' h τ, _ => fault K X' h τ
  | diverge K τ, _ => diverge K τ

/-- Payload map: act on normal payloads only. -/
def map (f : ∀ K, Y K → Z K) : T S P Y H → T S P Z H
  | normal K τ y => normal K τ (f K y)
  | refuse K τ => refuse K τ
  | fault K X' h τ => fault K X' h τ
  | diverge K τ => diverge K τ

theorem after_nil (t : T S P Y H) : t.after (Path.nil H) = t := by
  cases t <;> simp only [after, Path.nil_comp]

theorem after_after {K J : Finset L} (τ : Path S H K) (σ : Path S K J) (t : T S P Y J) :
    (t.after σ).after τ = t.after (τ.comp σ) := by
  cases t <;> simp only [after, Path.comp_assoc]

theorem after_bind {K : Finset L} (τ : Path S H K) (t : T S P Y K) (k : ∀ J, Y J → T S P Z J) :
    (t.after τ).bind k = (t.bind k).after τ := by
  cases t with
  | normal J σ y => exact (after_after τ σ (k J y)).symm
  | _ => rfl

/-- Left unit law. -/
theorem pure_bind (y : Y H) (k : ∀ K, Y K → T S P Z K) : (pure y).bind k = k H y :=
  after_nil _

/-- Right unit law. -/
theorem bind_pure (t : T S P Y H) : t.bind (fun _ y => pure y) = t := by
  cases t <;> simp only [bind, pure, after, Path.comp_nil]

/-- Associativity. -/
theorem bind_assoc (t : T S P X H) (k : ∀ K, X K → T S P Y K) (k' : ∀ K, Y K → T S P Z K) :
    (t.bind k).bind k' = t.bind (fun K x => (k K x).bind k') := by
  cases t with
  | normal K τ x => exact after_bind τ (k K x) k'
  | _ => rfl

/-! ### Frames -/

/-- Lift an element by a disjoint frame `y : Y F`. The events stay. The frame joins the live
set and the normal payload. -/
def frame (hP : FrameStable P) {F : Finset L} (t : T S P X H) (hd : Disjoint H F) (y : Y F) :
    T S P (tensor₀ X Y) (H ∪ F) :=
  match t with
  | normal K τ x =>
    normal (K ∪ F) (τ.lift hd)
      ⟨⟨K, F, Finset.disjoint_of_subset_left (S.run_sub τ.2) hd, rfl⟩, x, y⟩
  | refuse K τ => refuse (K ∪ F) (τ.lift hd)
  | fault K X' h τ =>
    fault (K ∪ F) X' (hP K X' F h (Finset.disjoint_of_subset_left (S.run_sub τ.2) hd))
      (τ.lift hd)
  | diverge K τ => diverge (K ∪ F) (τ.lift hd)

/-- Transport along an equality of footprints. -/
def recast {H' : Finset L} (h : H = H') (t : T S P Y H) : T S P Y H' := h ▸ t

/-- The right strength `T X ⊗ Y → T (X ⊗ Y)` of the Day tensor. -/
def st (hP : FrameStable P) (p : tensor₀ (T S P X) Y H) : T S P (tensor₀ X Y) H :=
  recast p.1.union (frame hP p.2.1 p.1.disjoint p.2.2)

variable (hP : FrameStable P) {F : Finset L}

/-- A frame keeps the events. -/
theorem frame_path (t : T S P X H) (hd : Disjoint H F) (y : Y F) :
    (frame hP t hd y).path = t.path := by
  cases t <;> rfl

/-- A frame keeps the stranded labels. -/
theorem frame_stranded (t : T S P X H) (hd : Disjoint H F) (y : Y F) :
    (frame hP t hd y).stranded = t.stranded := by
  cases t <;> rfl

/-- Exact frame: the frame labels join the held labels, and nothing else changes. -/
theorem frame_held (t : T S P X H) (hd : Disjoint H F) (y : Y F) :
    (frame hP t hd y).held = t.held ∪ F := by
  have hK : Disjoint t.residual F := Finset.disjoint_of_subset_left t.residual_sub hd
  cases t with
  | fault K X' h τ =>
    simp only [held, frame, residual, stranded]
    ext l
    have h1 : l ∈ X' → l ∉ F := fun hl =>
      Finset.disjoint_left.mp hK (P.sub K X' h hl)
    simp only [Finset.mem_sdiff, Finset.mem_union]
    grind
  | _ => simp [held, frame, residual, stranded]

/-- A frame agrees with the unit. -/
theorem frame_pure (x : X H) (hd : Disjoint H F) (y : Y F) :
    frame hP (pure x : T S P X H) hd y = pure ⟨⟨H, F, hd, rfl⟩, x, y⟩ := rfl

theorem frame_after {K : Finset L} (τ : Path S H K) (t : T S P X K) (hd : Disjoint H F)
    (hd' : Disjoint K F) (y : Y F) :
    frame hP (t.after τ) hd y = (frame hP t hd' y).after (τ.lift hd) := by
  cases t <;> rfl

/-- A frame agrees with bind: lifting a sequence is the sequence of the lifts. -/
theorem frame_bind (t : T S P X H) (k : ∀ K, X K → T S P Z K) (hd : Disjoint H F) (y : Y F) :
    frame hP (t.bind k) hd y =
      (frame hP t hd y).bind (fun _ p => recast p.1.union (frame hP (k p.1.left p.2.1)
        p.1.disjoint p.2.2)) := by
  cases t with
  | normal K τ x => exact frame_after hP τ (k K x) hd _ y
  | _ => rfl

/-! ### Accounting on answers -/

/-- Accounting for every answer element: its footprint is the disjoint union of held, stranded,
transferred and consumed labels. Under `strands` the stranded class can be nonempty. -/
theorem accounting (t : T S P Y H) :
    Partition4 H t.held t.stranded (S.transferredOf t.path) (S.consumedOf t.path) := by
  have hX : t.stranded ⊆ t.residual := by
    cases t with
    | fault K X' h τ => exact P.sub K X' h
    | _ => exact Finset.empty_subset _
  have hP : Partition3 H t.residual (S.transferredOf t.path) (S.consumedOf t.path) := by
    cases t <;> exact Path.partition _
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_,
    fun l => ?_⟩ <;>
  · have h1 := hP.cover l
    have h2 := hP.ab l
    have h3 := hP.ac l
    have h4 := hP.bc l
    have h5 : l ∈ t.stranded → l ∈ t.residual := fun h => hX h
    try simp only [held, Finset.mem_sdiff]
    grind

/-- Every normal element strands nothing, and its held, transferred and consumed labels partition
its footprint. Its payload sits at the held grade. -/
theorem normal_accounting (t : T S P Y H) (ht : t.isNormal = true) :
    t.stranded = ∅ ∧ t.held = t.residual ∧
      Partition3 H t.residual (S.transferredOf t.path) (S.consumedOf t.path) := by
  cases t with
  | normal K τ y => exact ⟨rfl, Finset.sdiff_empty, Path.partition τ⟩
  | _ => exact absurd ht (by simp [isNormal])

/-- Under `returns` no element strands a label. -/
theorem returns_stranded (t : T S returns Y H) : t.stranded = ∅ := by
  cases t with
  | fault K X' h τ => exact h
  | _ => rfl

end T

/-! ## Register Q89: a policy that strands every live label -/

/-- A policy that strands every live label at a fault. -/
def strandsAll : FaultPolicy L where
  admits K X := X = K
  sub _ _ h := h ▸ Finset.Subset.refl _

/-- `strandsAll` is not frame stable: a frame would be stranded with the rest. -/
theorem strandsAll_not_frameStable (r : L) : ¬ FrameStable (strandsAll : FaultPolicy L) := by
  intro h
  have := h ∅ ∅ {r} rfl (Finset.disjoint_empty_left _)
  simp [strandsAll] at this

/-- Under `strandsAll` a fault holds no owner, so no frame label survives a fault. -/
theorem strandsAll_holds_nothing {Y : Fam L} {H K X : Finset L} (h : strandsAll.admits K X)
    (τ : Path S H K) : (T.fault K X h τ : T S strandsAll Y H).held = ∅ := by
  change X = K at h
  subst h
  simp [T.held, T.residual, T.stranded]

/-! ## Closed output -/

/-- The closed output `Labels × I`: a payload only at the empty live set. -/
abbrev Closed (Lab : Type u) : Fam L := fun K => Lab × PLift (K = ∅)

/-- With closed output and no transfer, every normal element consumes each label of its
footprint. -/
theorem closed_consumes {P : FaultPolicy L} {Lab : Type u} {H : Finset L}
    (hS : ∀ a, S.transfer a = ∅) (t : T S P (Closed Lab) H) (ht : t.isNormal = true) :
    ∀ l ∈ H, ∃ a ∈ t.path, l ∈ S.consume a := by
  intro l hl
  cases t with
  | normal K τ y =>
    obtain ⟨_, ⟨hK⟩⟩ := y
    subst hK
    rcases (Path.partition τ).cover l |>.mp hl with h | h | h
    · simp at h
    · obtain ⟨a, _, ha⟩ := S.mem_transferredOf.mp h
      simp [hS a] at ha
    · exact S.mem_consumedOf.mp h
  | _ => exact absurd ht (by simp [T.isNormal])

/-- Cor 8: with closed output and no transfer, every normal element from `{r}` consumes
`r`. -/
theorem closed_output_disposes {P : FaultPolicy L} {Lab : Type u} (r : L)
    (hS : ∀ a, S.transfer a = ∅) (t : T S P (Closed Lab) {r}) (ht : t.isNormal = true) :
    ∃ a ∈ t.path, r ∈ S.consume a :=
  closed_consumes hS t ht r (Finset.mem_singleton_self r)

/-! ## The use and dispose signature -/

/-- Use and dispose of one label. -/
inductive UD (L : Type u) : Type u
  | use (l : L)
  | dispose (l : L)
  deriving DecidableEq

/-- The support of an action. -/
abbrev UD.supp : UD L → Finset L
  | .use l => {l}
  | .dispose l => {l}

/-- The labels that an action consumes. -/
abbrev UD.used : UD L → Finset L
  | .use _ => ∅
  | .dispose l => {l}

/-- The signature with `use` and `dispose`; `dispose` is its only consuming action. -/
abbrev ud : Sig L where
  Act := UD L
  req := UD.supp
  consume := UD.used
  transfer _ := ∅
  disjoint _ := Finset.disjoint_empty_right _
  consume_sub a := by cases a <;> simp
  transfer_sub _ := Finset.empty_subset _

/-- No silent normal exit: every normal element of `T ud P (Closed Lab) {r}` disposes `r`. -/
theorem no_silent_normal {P : FaultPolicy L} {Lab : Type u} (r : L)
    (t : T ud P (Closed Lab) {r}) (ht : t.isNormal = true) : UD.dispose r ∈ t.path := by
  obtain ⟨a, ha, hr⟩ := closed_output_disposes r (fun _ => rfl) t ht
  cases a with
  | use l => simp at hr
  | dispose l =>
    simp only [UD.used, Finset.mem_singleton] at hr
    exact hr ▸ ha

/-! ## Pins -/

/-- The owner `Cap r` at one world. -/
abbrev Cap (r : L) : Fam L := fun H => {_x : PUnit.{u + 1} // H = {r}}

/-- The unit test `I` at one world. -/
abbrev Unit₀ : Fam L := fun H => {_x : PUnit.{u + 1} // H = ∅}

omit [DecidableEq L] in
/-- No graded map drops `r` into the unit. -/
theorem cap_to_unit_empty (r : L) : IsEmpty (∀ H, Cap r H → (Unit₀ : Fam L) H) :=
  ⟨fun f => Finset.singleton_ne_empty r (f {r} ⟨⟨⟩, rfl⟩).2⟩

/-- Constant-answer failure: with the constant answer `Bool`, the commands from `Cap r` are
exactly two, and neither records an event for `r`. -/
def cap_cmd_equiv (r : L) : (∀ H, Cap r H → ULift.{u} Bool) ≃ ULift.{u} Bool where
  toFun f := f {r} ⟨⟨⟩, rfl⟩
  invFun b := fun _ _ => b
  left_inv f := by
    funext H c
    obtain ⟨⟨⟩, hc⟩ := c
    subst hc
    rfl
  right_inv _ := rfl

omit [DecidableEq L] in
/-- The two constant-answer commands differ. -/
theorem const_answer_drops (r : L) :
    (cap_cmd_equiv r).symm ⟨true⟩ ≠ (cap_cmd_equiv r).symm ⟨false⟩ := by
  intro h
  have := congrArg (cap_cmd_equiv r) h
  simp at this

/-- All paths from `H` of length at most `n` over a list of actions. -/
def paths (S : Sig L) (alphabet : List S.Act) : ℕ → (H : Finset L) → List (Σ K, Path S H K)
  | 0, H => [⟨H, Path.nil H⟩]
  | n + 1, H => ⟨H, Path.nil H⟩ :: alphabet.flatMap fun a =>
      if h : S.req a ⊆ H then
        (paths S alphabet n (H \ S.drop a)).map fun p => ⟨p.1, Path.cons a h p.2⟩
      else []

/-- The elements of `T` on those paths: every normal payload, one refusal, one fault that
strands nothing, and one divergence per path. -/
def elems (S : Sig L) (P : FaultPolicy L) {Y : Fam L} (ys : ∀ K, List (Y K))
    (h0 : ∀ K, P.admits K ∅) (alphabet : List S.Act) (n : ℕ) (H : Finset L) :
    List (T S P Y H) :=
  (paths S alphabet n H).flatMap fun p =>
    (ys p.1).map (T.normal p.1 p.2) ++ [T.refuse p.1 p.2, T.fault p.1 ∅ (h0 p.1) p.2,
      T.diverge p.1 p.2]

/-- The payloads of `Closed Bool`. -/
def closedBool (K : Finset Unit) : List ((Closed Bool : Fam Unit) K) :=
  if h : K = ∅ then [(false, ⟨h⟩), (true, ⟨h⟩)] else []

/-- The auditor's bound-3 fibre `T ud returns (Closed Bool) {r}`. -/
abbrev auditFibre : List (T ud returns (Closed Bool) ({()} : Finset Unit)) :=
  elems ud returns closedBool (fun _ => rfl) [UD.use (), UD.dispose ()] 3 {()}

/-- The auditor's counts: 27 elements, 6 normal, 0 normal without `dispose r`, and 12
non-normal elements that keep `r` (audit E10). -/
theorem audit_counts :
    auditFibre.length = 27 ∧ (auditFibre.filter T.isNormal).length = 6 ∧
      (auditFibre.filter fun t => t.isNormal && !(t.path.contains (UD.dispose ()))).length = 0 ∧
      (auditFibre.filter fun t => !t.isNormal && !(t.path.contains (UD.dispose ()))).length
        = 12 := by
  decide

/-- The live-owner bundle `B`: one element at each grade, read as the live owners of that
grade. -/
abbrev Live : Fam L := fun _ => PUnit

omit [DecidableEq L] in
/-- `B` is terminal: there is one graded map into it. -/
theorem live_terminal (A : Fam L) (f g : ∀ H, A H → (Live : Fam L) H) : f = g := by
  funext H a
  rfl

/-- The live labels that an element of `B` at grade `H` claims. -/
def liveOf {H : Finset L} (_ : (Live : Fam L) H) : Finset L := H

/-- A graded map from answers to `B` preserves authority when its image claims only held
labels. -/
def PreservesAuthority {P : FaultPolicy L} {Y : Fam L}
    (f : ∀ H, T S P Y H → (Live : Fam L) H) : Prop :=
  ∀ H (t : T S P Y H), liveOf (f H t) ⊆ t.held

/-- The completed disposal history `dispose r; normal` at `{r}`. -/
def disposal {P : FaultPolicy L} {Lab : Type u} (r : L) (lab : Lab) :
    T ud P (Closed Lab) {r} :=
  T.normal ∅ ⟨[UD.dispose r], by simp [Sig.run, Sig.drop]⟩ (lab, ⟨rfl⟩)

/-- Prop 10: the unique map from answers to `B` sends the completed disposal at `{r}` to a
live owner `r`, which the disposal does not hold. So no map to `B` preserves authority. -/
theorem no_reified_answer {P : FaultPolicy L} {Lab : Type u} (r : L) (lab : Lab)
    (f : ∀ H, T ud P (Closed Lab) H → (Live : Fam L) H) :
    UD.dispose r ∈ (disposal (P := P) r lab).path ∧ (disposal (P := P) r lab).held = ∅ ∧
      liveOf (f {r} (disposal r lab)) = {r} ∧ ¬ PreservesAuthority f := by
  refine ⟨List.mem_singleton_self _, rfl, rfl, fun h => ?_⟩
  have := h {r} (disposal r lab)
  simp [liveOf, disposal, T.held, T.residual, T.stranded] at this

/-! ## Instantiation in the owned model -/

section Owned

variable {C : Type u} [Category.{u} C] {Γ : C ⥤ Type u}

/-- The trajectory answer object over a pure context: `T` at each world, acting on payloads. -/
def TO (S : Sig L) (P : FaultPolicy L) (R : Owned Γ L) : Owned Γ L := fun H => {
  obj := fun x => T S P (fun K => (R K).obj x) H
  map := fun f => ↾T.map (fun K => (R K).map f)
  map_id := fun x => by ext t; cases t <;> simp [T.map]
  map_comp := fun f g => by ext t; cases t <;> simp [T.map] }

/-- Equal force, unequal discard: two suspensions with the same force command and different
discard commands differ, for every answer object. -/
theorem force_eq_discard_ne (R E M N : Owned Γ L) (c : Cmd R E M) (d₁ d₂ : Cmd R E N)
    (h : d₁ ≠ d₂) :
    (up6 R E M N ((up6 R E M N).symm (c, d₁))).1 =
        (up6 R E M N ((up6 R E M N).symm (c, d₂))).1 ∧
      (up6 R E M N).symm (c, d₁) ≠ (up6 R E M N).symm (c, d₂) := by
  refine ⟨by rw [force_beta, force_beta], fun he => h ?_⟩
  have := congrArg (fun t => (up6 R E M N t).2) he
  simpa only [discard_beta] using this

variable (P : FaultPolicy L) (R E M N : Owned Γ L)

example : (E ⟶ Once (TO S P R) M N) ≃ Cmd (TO S P R) E M × Cmd (TO S P R) E N :=
  up6 (TO S P R) E M N

example (c : Cmd (TO S P R) E M) (d : Cmd (TO S P R) E N) :
    (up6 (TO S P R) E M N ((up6 (TO S P R) E M N).symm (c, d))).1 = c :=
  force_beta (TO S P R) E M N c d

example (c : Cmd (TO S P R) E M) (d : Cmd (TO S P R) E N) :
    (up6 (TO S P R) E M N ((up6 (TO S P R) E M N).symm (c, d))).2 = d :=
  discard_beta (TO S P R) E M N c d

example (t : E ⟶ Once (TO S P R) M N) :
    (up6 (TO S P R) E M N).symm (up6 (TO S P R) E M N t) = t :=
  additive_eta (TO S P R) E M N t

end Owned

/-! ## Strength unit and associativity

`frame_empty`: a frame by the empty footprint is the identity, after the right unitor.
`frame_frame`: two frames by `F` and then `G` are one frame by `F ∪ G`, after the associator.
Both hold for every frame stable policy. The residual changes only by `K ∪ ∅ = K` and by union
associativity. The events stay. -/

namespace T

variable {P : FaultPolicy L} {X Y Z : Fam L} {H : Finset L}

/-- The right unitor inverse with a payload `y` at the empty footprint. -/
def unitR (y : Y ∅) (K : Finset L) (x : X K) : tensor₀ X Y K :=
  ⟨⟨K, ∅, Finset.disjoint_empty_right K, Finset.union_empty K⟩, x, y⟩

/-- The associator `(X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)`. -/
def assoc (K : Finset L) : tensor₀ (tensor₀ X Y) Z K → tensor₀ X (tensor₀ Y Z) K
  | ⟨s, ⟨s', x, y⟩, z⟩ =>
    ⟨⟨s'.left, s'.right ∪ s.right, by
        have h1 := s'.disjoint
        have h2 := s.disjoint
        have h3 := s'.union
        rw [Finset.disjoint_union_right]
        exact ⟨h1, Finset.disjoint_of_subset_left (Finset.Subset.trans Finset.subset_union_left h3.le) h2⟩,
      by rw [← Finset.union_assoc, s'.union, s.union]⟩,
      x, ⟨⟨s'.right, s.right, by
        have h2 := s.disjoint
        have h3 := s'.union
        exact Finset.disjoint_of_subset_left (Finset.Subset.trans Finset.subset_union_right h3.le) h2, rfl⟩, y, z⟩⟩

/-- `recast` on a normal exit moves only the start of its path. -/
theorem recast_normal {H' K : Finset L} (h : H = H') (τ : Path S H K) (y : Y K) :
    recast h (normal K τ y : T S P Y H) = normal K ⟨τ.1, h ▸ τ.2⟩ y := by
  subst h
  rfl

/-- `recast` on a refusal moves only the start of its path. -/
theorem recast_refuse {H' K : Finset L} (h : H = H') (τ : Path S H K) :
    recast h (refuse K τ : T S P Y H) = refuse K ⟨τ.1, h ▸ τ.2⟩ := by
  subst h
  rfl

/-- `recast` on a fault moves only the start of its path. -/
theorem recast_fault {H' K X' : Finset L} (h : H = H') (hX : P.admits K X') (τ : Path S H K) :
    recast h (fault K X' hX τ : T S P Y H) = fault K X' hX ⟨τ.1, h ▸ τ.2⟩ := by
  subst h
  rfl

/-- `recast` on a divergence moves only the start of its path. -/
theorem recast_diverge {H' K : Finset L} (h : H = H') (τ : Path S H K) :
    recast h (diverge K τ : T S P Y H) = diverge K ⟨τ.1, h ▸ τ.2⟩ := by
  subst h
  rfl

/-- Two normal exits are equal when their residuals and actions are equal and their payloads
agree. -/
theorem normal_congr {K K' : Finset L} (h : K = K') (τ : Path S H K) (τ' : Path S H K')
    (hτ : τ.1 = τ'.1) (y : Y K) (y' : Y K') (hy : HEq y y') :
    (normal K τ y : T S P Y H) = normal K' τ' y' := by
  subst h
  cases Subtype.ext hτ
  cases hy
  rfl

/-- Two refusals are equal when their residuals and actions are equal. -/
theorem refuse_congr {K K' : Finset L} (h : K = K') (τ : Path S H K) (τ' : Path S H K')
    (hτ : τ.1 = τ'.1) : (refuse K τ : T S P Y H) = refuse K' τ' := by
  subst h
  cases Subtype.ext hτ
  rfl

/-- Two faults with one stranded set are equal when their residuals and actions are equal. -/
theorem fault_congr {K K' X' : Finset L} (h : K = K') (hX : P.admits K X')
    (hX' : P.admits K' X') (τ : Path S H K) (τ' : Path S H K') (hτ : τ.1 = τ'.1) :
    (fault K X' hX τ : T S P Y H) = fault K' X' hX' τ' := by
  subst h
  cases Subtype.ext hτ
  rfl

/-- Two divergences are equal when their residuals and actions are equal. -/
theorem diverge_congr {K K' : Finset L} (h : K = K') (τ : Path S H K) (τ' : Path S H K')
    (hτ : τ.1 = τ'.1) : (diverge K τ : T S P Y H) = diverge K' τ' := by
  subst h
  cases Subtype.ext hτ
  rfl

/-- A tensor payload does not depend on the proof of its union. -/
theorem tensor_heq {G G' A B : Finset L} (h : G = G') (hd : Disjoint A B) (hu : A ∪ B = G)
    (hu' : A ∪ B = G') (x : X A) (y : Y B) :
    HEq (⟨⟨A, B, hd, hu⟩, x, y⟩ : tensor₀ X Y G) (⟨⟨A, B, hd, hu'⟩, x, y⟩ : tensor₀ X Y G') := by
  subst h
  rfl

variable (hP : FrameStable P)

/-- Strength unit: a frame by the empty footprint is the identity, after the right unitor. -/
theorem frame_empty (t : T S P X H) (hd : Disjoint H ∅) (y : Y ∅) :
    recast (Finset.union_empty H) (frame hP t hd y) = t.map (unitR y) := by
  cases t with
  | normal K τ x =>
    rw [frame, recast_normal]
    exact normal_congr (Finset.union_empty K) _ _ rfl _ _
      (tensor_heq (Finset.union_empty K) _ _ _ x y)
  | refuse K τ =>
    rw [frame, recast_refuse]
    exact refuse_congr (Finset.union_empty K) _ _ rfl
  | fault K X' h τ =>
    rw [frame, recast_fault]
    exact fault_congr (Finset.union_empty K) _ _ _ _ rfl
  | diverge K τ =>
    rw [frame, recast_diverge]
    exact diverge_congr (Finset.union_empty K) _ _ rfl

/-- Strength associativity: a frame by `F` and then by `G` is one frame by `F ∪ G`, after the
associator. -/
theorem frame_frame {F G : Finset L} (t : T S P X H) (hd : Disjoint H F)
    (hd' : Disjoint (H ∪ F) G) (y : Y F) (z : Z G) :
    recast (Finset.union_assoc H F G) ((frame hP (frame hP t hd y) hd' z).map assoc) =
      frame hP t (Finset.disjoint_union_right.mpr ⟨hd, (Finset.disjoint_union_left.mp hd').1⟩)
        ⟨⟨F, G, (Finset.disjoint_union_left.mp hd').2, rfl⟩, y, z⟩ := by
  cases t with
  | normal K τ x =>
    simp only [frame, map, assoc]
    rw [recast_normal]
    exact normal_congr (Finset.union_assoc K F G) _ _ rfl _ _
      (tensor_heq (Y := tensor₀ Y Z) (Finset.union_assoc K F G) _ _ _ x
        ⟨⟨F, G, (Finset.disjoint_union_left.mp hd').2, rfl⟩, y, z⟩)
  | refuse K τ =>
    simp only [frame, map]
    rw [recast_refuse]
    exact refuse_congr (Finset.union_assoc K F G) _ _ rfl
  | fault K X' h τ =>
    simp only [frame, map]
    rw [recast_fault]
    exact fault_congr (Finset.union_assoc K F G) _ _ _ _ rfl
  | diverge K τ =>
    simp only [frame, map]
    rw [recast_diverge]
    exact diverge_congr (Finset.union_assoc K F G) _ _ rfl

/-- The unit law at the unit family `Unit₀`. -/
theorem frame_unit (t : T S P X H) (hd : Disjoint H ∅) :
    recast (Finset.union_empty H) (frame (Y := Unit₀) hP t hd ⟨⟨⟩, rfl⟩) =
      t.map (unitR (Y := Unit₀) ⟨⟨⟩, rfl⟩) :=
  frame_empty hP t hd _

end T

end Minerva.Affect.Trajectory

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.Trajectory.Sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig

/-- info: 'Minerva.Affect.Trajectory.Partition3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Partition3

/-- info: 'Minerva.Affect.Trajectory.Partition4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Partition4

/-- info: 'Minerva.Affect.Trajectory.Sig.drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.drop

/-- info: 'Minerva.Affect.Trajectory.Sig.drop_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.drop_sub

/-- info: 'Minerva.Affect.Trajectory.Sig.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.run

/-- info: 'Minerva.Affect.Trajectory.Sig.consumedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.consumedOf

/-- info: 'Minerva.Affect.Trajectory.Sig.transferredOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.transferredOf

/-- info: 'Minerva.Affect.Trajectory.Sig.run_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.run_append

/-- info: 'Minerva.Affect.Trajectory.Sig.run_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.run_sub

/-- info: 'Minerva.Affect.Trajectory.Sig.run_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.run_frame

/-- info: 'Minerva.Affect.Trajectory.Sig.consumedOf_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.consumedOf_cons

/-- info: 'Minerva.Affect.Trajectory.Sig.transferredOf_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.transferredOf_cons

/-- info: 'Minerva.Affect.Trajectory.Sig.mem_consumedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.mem_consumedOf

/-- info: 'Minerva.Affect.Trajectory.Sig.mem_transferredOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.mem_transferredOf

/-- info: 'Minerva.Affect.Trajectory.Path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Path

/-- info: 'Minerva.Affect.Trajectory.Path.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Path.nil

/-- info: 'Minerva.Affect.Trajectory.Path.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Path.comp

/-- info: 'Minerva.Affect.Trajectory.Path.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Path.cons

/-- info: 'Minerva.Affect.Trajectory.Path.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Path.lift

/-- info: 'Minerva.Affect.Trajectory.Path.nil_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Path.nil_comp

/-- info: 'Minerva.Affect.Trajectory.Path.comp_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Path.comp_nil

/-- info: 'Minerva.Affect.Trajectory.Path.comp_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Path.comp_assoc

/-- info: 'Minerva.Affect.Trajectory.Path.partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Path.partition

/-- info: 'Minerva.Affect.Trajectory.Partition3.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Partition3.step

/-- info: 'Minerva.Affect.Trajectory.Sig.consumedOf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.consumedOf_append

/-- info: 'Minerva.Affect.Trajectory.Sig.transferredOf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Sig.transferredOf_append

/-- info: 'Minerva.Affect.Trajectory.Path.prefix_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Path.prefix_partition

/-- info: 'Minerva.Affect.Trajectory.Path.no_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Path.no_reuse

/-- info: 'Minerva.Affect.Trajectory.FaultPolicy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.FaultPolicy

/-- info: 'Minerva.Affect.Trajectory.returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.returns

/-- info: 'Minerva.Affect.Trajectory.strands' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.strands

/-- info: 'Minerva.Affect.Trajectory.FrameStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.FrameStable

/-- info: 'Minerva.Affect.Trajectory.returns_frameStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.returns_frameStable

/-- info: 'Minerva.Affect.Trajectory.strands_frameStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.strands_frameStable

/-- info: 'Minerva.Affect.Trajectory.T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T

/-- info: 'Minerva.Affect.Trajectory.T.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.path

/-- info: 'Minerva.Affect.Trajectory.T.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.residual

/-- info: 'Minerva.Affect.Trajectory.T.stranded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.stranded

/-- info: 'Minerva.Affect.Trajectory.T.held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.held

/-- info: 'Minerva.Affect.Trajectory.T.isNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.isNormal

/-- info: 'Minerva.Affect.Trajectory.T.residual_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.residual_sub

/-- info: 'Minerva.Affect.Trajectory.T.pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.pure

/-- info: 'Minerva.Affect.Trajectory.T.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.after

/-- info: 'Minerva.Affect.Trajectory.T.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.bind

/-- info: 'Minerva.Affect.Trajectory.T.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.map

/-- info: 'Minerva.Affect.Trajectory.T.after_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.after_nil

/-- info: 'Minerva.Affect.Trajectory.T.after_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.after_after

/-- info: 'Minerva.Affect.Trajectory.T.after_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.after_bind

/-- info: 'Minerva.Affect.Trajectory.T.pure_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.pure_bind

/-- info: 'Minerva.Affect.Trajectory.T.bind_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.bind_pure

/-- info: 'Minerva.Affect.Trajectory.T.bind_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.bind_assoc

/-- info: 'Minerva.Affect.Trajectory.T.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.frame

/-- info: 'Minerva.Affect.Trajectory.T.recast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.recast

/-- info: 'Minerva.Affect.Trajectory.T.st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.st

/-- info: 'Minerva.Affect.Trajectory.T.frame_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.frame_path

/-- info: 'Minerva.Affect.Trajectory.T.frame_stranded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.frame_stranded

/-- info: 'Minerva.Affect.Trajectory.T.frame_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.frame_held

/-- info: 'Minerva.Affect.Trajectory.T.frame_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.frame_pure

/-- info: 'Minerva.Affect.Trajectory.T.frame_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.frame_after

/-- info: 'Minerva.Affect.Trajectory.T.frame_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.frame_bind

/-- info: 'Minerva.Affect.Trajectory.T.accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.accounting

/-- info: 'Minerva.Affect.Trajectory.T.normal_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.normal_accounting

/-- info: 'Minerva.Affect.Trajectory.T.returns_stranded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.returns_stranded

/-- info: 'Minerva.Affect.Trajectory.strandsAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.strandsAll

/-- info: 'Minerva.Affect.Trajectory.strandsAll_not_frameStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.strandsAll_not_frameStable

/-- info: 'Minerva.Affect.Trajectory.strandsAll_holds_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.strandsAll_holds_nothing

/-- info: 'Minerva.Affect.Trajectory.Closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Closed

/-- info: 'Minerva.Affect.Trajectory.closed_consumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.closed_consumes

/-- info: 'Minerva.Affect.Trajectory.closed_output_disposes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.closed_output_disposes

/-- info: 'Minerva.Affect.Trajectory.UD' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.UD

/-- info: 'Minerva.Affect.Trajectory.UD.supp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.UD.supp

/-- info: 'Minerva.Affect.Trajectory.UD.used' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.UD.used

/-- info: 'Minerva.Affect.Trajectory.ud' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.ud

/-- info: 'Minerva.Affect.Trajectory.no_silent_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.no_silent_normal

/-- info: 'Minerva.Affect.Trajectory.Cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Cap

/-- info: 'Minerva.Affect.Trajectory.Unit₀' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Unit₀

/-- info: 'Minerva.Affect.Trajectory.cap_to_unit_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.cap_to_unit_empty

/-- info: 'Minerva.Affect.Trajectory.cap_cmd_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.cap_cmd_equiv

/-- info: 'Minerva.Affect.Trajectory.const_answer_drops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.const_answer_drops

/-- info: 'Minerva.Affect.Trajectory.paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.paths

/-- info: 'Minerva.Affect.Trajectory.elems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.elems

/-- info: 'Minerva.Affect.Trajectory.closedBool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.closedBool

/-- info: 'Minerva.Affect.Trajectory.auditFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.auditFibre

/-- info: 'Minerva.Affect.Trajectory.audit_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.audit_counts

/-- info: 'Minerva.Affect.Trajectory.Live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Live

/-- info: 'Minerva.Affect.Trajectory.live_terminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.live_terminal

/-- info: 'Minerva.Affect.Trajectory.liveOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.liveOf

/-- info: 'Minerva.Affect.Trajectory.PreservesAuthority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.PreservesAuthority

/-- info: 'Minerva.Affect.Trajectory.disposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.disposal

/-- info: 'Minerva.Affect.Trajectory.no_reified_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.no_reified_answer

/-- info: 'Minerva.Affect.Trajectory.TO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.TO

/-- info: 'Minerva.Affect.Trajectory.force_eq_discard_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.force_eq_discard_ne

/-- info: 'Minerva.Affect.Trajectory.T.unitR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.unitR

/-- info: 'Minerva.Affect.Trajectory.T.assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.assoc

/-- info: 'Minerva.Affect.Trajectory.T.recast_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.recast_normal

/-- info: 'Minerva.Affect.Trajectory.T.recast_refuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.recast_refuse

/-- info: 'Minerva.Affect.Trajectory.T.recast_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.recast_fault

/-- info: 'Minerva.Affect.Trajectory.T.recast_diverge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.recast_diverge

/-- info: 'Minerva.Affect.Trajectory.T.normal_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.normal_congr

/-- info: 'Minerva.Affect.Trajectory.T.refuse_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.refuse_congr

/-- info: 'Minerva.Affect.Trajectory.T.fault_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.fault_congr

/-- info: 'Minerva.Affect.Trajectory.T.diverge_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.diverge_congr

/-- info: 'Minerva.Affect.Trajectory.T.tensor_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.tensor_heq

/-- info: 'Minerva.Affect.Trajectory.T.frame_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.frame_empty

/-- info: 'Minerva.Affect.Trajectory.T.frame_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.frame_frame

/-- info: 'Minerva.Affect.Trajectory.T.frame_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.T.frame_unit
