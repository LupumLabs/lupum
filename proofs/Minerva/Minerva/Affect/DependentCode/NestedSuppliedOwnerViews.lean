import Minerva.Affect.DependentCode.NestedSuppliedTransport
import Minerva.Affect.DependentCode.NestedSuppliedOccurrenceSubstitution

/-! Concrete typed instantiation of retained owner references and dependent parent views.
All cut snapshots and selected sources come from the original supplied witness. -/

namespace Minerva.Affect.DependentCode.Nested.OwnerView

open Minerva.Affect.DependentCode Minerva.Affect.DependentCode.Nested
open Minerva.Affect.ScheduleBank

set_option backward.isDefEq.respectTransparency false

abbrev CutRef {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (depth : Nat) :=
  (supplied.take depth).Token

def cutSnapshot {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (depth : Nat)
    (reference : CutRef supplied depth) : LawfulPackets (code.prefixContext ctx depth) :=
  cast (congrArg LawfulPackets (code.prefix_finalContext ctx depth))
    ((supplied.take depth).final reference)

structure InstantiationFrame {source target : Context} {code : Code}
    (formed : Formed target code) where
  table : TypedSubst source target
  snapshot : LawfulPackets source
  original : Supplied formed (pullSnapshot table snapshot)

def InstantiationFrame.current {source target : Context} {code : Code}
    {formed : Formed target code} (frame : InstantiationFrame (source := source) formed) :=
  frame.original.subst frame.table frame.snapshot

def InstantiationFrame.coordinate {source target : Context} {code : Code}
    {formed : Formed target code} (frame : InstantiationFrame (source := source) formed)
    (depth : Nat) : CutRef frame.original depth ≃ CutRef frame.current depth :=
  (frame.original.cutPullEquivAt frame.table frame.snapshot rfl depth).symm

structure Ref {source target : Context} {code : Code} {formed : Formed target code}
    (frame : InstantiationFrame (source := source) formed) (depth : Nat) where
  original : CutRef frame.original depth

def Ref.current {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (reference : Ref frame depth) : CutRef frame.current depth :=
  frame.coordinate depth reference.original

def Ref.parent {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {m n : Nat}
    (bounded : m ≤ n) (reference : Ref frame n) : Ref frame m :=
  ⟨frame.original.restrictCut m n bounded reference.original⟩

def Ref.originalSnapshot {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (reference : Ref frame depth) : LawfulPackets (code.prefixContext target depth) :=
  cutSnapshot frame.original depth reference.original

def Ref.currentSnapshot {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (reference : Ref frame depth) :
    LawfulPackets ((code.subst frame.table.data).prefixContext source depth) :=
  cutSnapshot frame.current depth reference.current

structure ParentVector {source target : Context} {code : Code} {formed : Formed target code}
    (frame : InstantiationFrame (source := source) formed) (m n q : Nat) where
  point : Ref frame n
  parents : Fin q → Ref frame m

def ParentVector.ownParents {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {m n : Nat}
    (bounded : m ≤ n) (point : Ref frame n) (q : Nat) : ParentVector frame m n q :=
  ⟨point, fun _ => point.parent bounded⟩

structure ChildParentVector {source target : Context} {code : Code} {formed : Formed target code}
    (frame : InstantiationFrame (source := source) formed) (m n : Nat)
    {expression origin : Expr}
    (read : Has (code.prefixContext target n) expression (.value .ordinal origin)) where
  point : Ref frame n
  parents : Fin ((point.originalSnapshot.eval read).2.val) → Ref frame m

def Ref.originalFormation {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (reference : Ref frame depth) : CtxOK (code.prefixContext target depth) :=
  reference.originalSnapshot.formed

private theorem subst_heq {source target otherSource otherTarget : Nat}
    (first : ScopedSubst source target) (second : ScopedSubst otherSource otherTarget)
    (sources : source = otherSource) (targets : target = otherTarget)
    (same : HEq first second) (code : Code) : code.subst first = code.subst second := by
  cases sources
  cases targets
  cases eq_of_heq same
  rfl

private theorem lifted_code {source target : Context} (table : TypedSubst source target)
    (family : Family) (origin : Expr) (annotation : Has target origin (.read family.domain))
    (code : Code) : code.subst (table.lift family origin annotation).data = code.subst table.data.lift :=
  subst_heq _ _
    (by simp only [List.length_append, List.length_singleton])
    (by simp only [List.length_append, List.length_singleton])
    (TypedSubst.lift_data table family origin annotation) code

private theorem cutSnapshot_castCode {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot)
    (depth : Nat) (token : CutRef (supplied.castCode same) depth) :
    cast (congrArg LawfulPackets (congrArg (fun raw => raw.prefixContext ctx depth) same))
        (cutSnapshot supplied depth (supplied.castCodeCutToken same depth token)) =
      cutSnapshot (supplied.castCode same) depth token := by
  cases same
  rfl

private theorem pull_cast {source other target : Context} (contexts : source = other)
    (table : TypedSubst source target) (snapshot : LawfulPackets source) :
    pullSnapshot (cast (congrArg (fun ctx => TypedSubst ctx target) contexts) table)
        (cast (congrArg LawfulPackets contexts) snapshot) = pullSnapshot table snapshot := by
  cases contexts
  rfl

theorem cutSnapshot_pull {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (table : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot table snapshot = original) (depth : Nat)
      (token : CutRef (supplied.substAt table snapshot same) depth),
      pullSnapshot (Supplied.prefixTable formed table depth)
          (cutSnapshot (supplied.substAt table snapshot same) depth token) =
        cutSnapshot supplied depth (supplied.cutPullEquivAt table snapshot same depth token) := by
  induction supplied with
  | done => intros; assumption
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source table snapshot same depth token
      cases depth with
      | zero => exact same
      | succ depth =>
          let E := Scheduled.Site.substEquiv actual.raw table.data.root.raw table.data.image
          let lifted := table.lift family origin annotation
          let sameCode := lifted_code table family origin annotation continuation
          let current := extendAt (table.applyHas annotation) (actual.subst table).formed snapshot token.1
          have related : pullSnapshot lifted current = extendAt annotation actual.formed original (E.symm token.1) := by
            have extended := extendAt_substitution annotation actual.formed table snapshot (E.symm token.1)
            rw [show E (E.symm token.1) = token.1 from E.apply_symm_apply token.1] at extended
            exact extended.trans (congrArg (fun root => extendAt annotation actual.formed root (E.symm token.1)) same)
          let child := (next (E.symm token.1)).substAt lifted current related
          let sameContext := congrArg (fun raw => raw.prefixContext
            (source ++ [⟨family, origin.subst table.data.root.raw table.data.image⟩]) depth) sameCode
          change pullSnapshot (cast (congrArg (fun ctx => TypedSubst ctx
              (continuation.prefixContext (target ++ [⟨family, origin⟩]) depth)) sameContext)
              (Supplied.prefixTable body lifted depth))
            (cutSnapshot (child.castCode sameCode) depth token.2) = _
          rw [← cutSnapshot_castCode sameCode child depth token.2]
          exact (pull_cast sameContext (Supplied.prefixTable body lifted depth)
            (cutSnapshot child depth (child.castCodeCutToken sameCode depth token.2))).trans
              (ih (E.symm token.1) lifted current related depth _)

private theorem castCode_restrict {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot)
    {m n : Nat} (bounded : m ≤ n) (token : CutRef (supplied.castCode same) n) :
    supplied.castCodeCutToken same m ((supplied.castCode same).restrictCut m n bounded token) =
      supplied.restrictCut m n bounded (supplied.castCodeCutToken same n token) := by
  cases same
  rfl

private theorem castCode_cut_bank {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot) (depth : Nat) :
    Bank.map (supplied.castCodeCutToken same depth) ((supplied.castCode same).take depth).bank =
      (supplied.take depth).bank := by
  cases same
  exact Bank.map_id _

private theorem site_bank (code : Scheduled.Code) (rootImage : Expr) (image : Nat → Expr) :
    Bank.map (Scheduled.Site.substEquiv code rootImage image) (siteBank code) =
      siteBank (code.subst rootImage image) := by
  unfold siteBank Bank.map
  rw [← Scheduled.sites_substitution code rootImage image]
  simp only [List.map_map, Function.comp_def, Scheduled.Site.release_substitution]

private theorem site_bank_inverse (code : Scheduled.Code) (rootImage : Expr) (image : Nat → Expr) :
    Bank.map (Scheduled.Site.substEquiv code rootImage image).symm
      (siteBank (code.subst rootImage image)) = siteBank code := by
  rw [← site_bank code rootImage image]
  simp only [Bank.map, List.map_map, Function.comp_def, Equiv.symm_apply_apply]
  exact List.map_id _

theorem cutPull_bank {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (table : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot table snapshot = original) (depth : Nat),
      Bank.map (supplied.cutPullEquivAt table snapshot same depth)
        ((supplied.substAt table snapshot same).take depth).bank = (supplied.take depth).bank := by
  induction supplied with
  | done => intros; rfl
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source table snapshot same depth
      cases depth with
      | zero => rfl
      | succ depth =>
          let E := Scheduled.Site.substEquiv actual.raw table.data.root.raw table.data.image
          let lifted := table.lift family origin annotation
          let sameCode := lifted_code table family origin annotation continuation
          let current := fun site : Scheduled.Site (actual.subst table).raw =>
            extendAt (table.applyHas annotation) (actual.subst table).formed snapshot site
          have related : ∀ site, pullSnapshot lifted (current site) =
              extendAt annotation actual.formed original (E.symm site) := by
            intro site
            have extended := extendAt_substitution annotation actual.formed table snapshot (E.symm site)
            rw [show E (E.symm site) = site from E.apply_symm_apply site] at extended
            exact extended.trans (congrArg (fun root => extendAt annotation actual.formed root (E.symm site)) same)
          let child := fun site : Scheduled.Site (actual.subst table).raw =>
            ((next (E.symm site)).substAt lifted (current site) (related site)).castCode sameCode
          let childMap := fun site : Scheduled.Site (actual.subst table).raw =>
            (Supplied.castCodeCutToken sameCode
              ((next (E.symm site)).substAt lifted (current site) (related site)) depth).trans
                ((next (E.symm site)).cutPullEquivAt lifted (current site) (related site) depth)
          change Bank.map (fun pair => (⟨E.symm pair.1, childMap pair.1 pair.2⟩ :
            Sigma fun site => ((next site).take depth).Token))
            (Bank.bindSigma (siteBank (actual.subst table).raw) (fun site => ((child site).take depth).bank)) = _
          have natural := Bank.bindSigma_naturality E.symm (fun site => childMap site)
            (siteBank (actual.subst table).raw) (fun site => ((child site).take depth).bank)
            (fun site => ((next site).take depth).bank) (by
              intro site
              change Bank.map
                (((next (E.symm site)).cutPullEquivAt lifted (current site) (related site) depth) ∘
                  (Supplied.castCodeCutToken sameCode
                    ((next (E.symm site)).substAt lifted (current site) (related site)) depth))
                ((child site).take depth).bank = _
              rw [← Bank.map_map, castCode_cut_bank, ih (E.symm site) lifted (current site) (related site)])
          exact natural.trans (by
            dsimp only [Scheduled.Program.subst]
            rw [site_bank_inverse]
            rfl)

theorem InstantiationFrame.coordinate_bank {source target : Context} {code : Code}
    {formed : Formed target code} (frame : InstantiationFrame (source := source) formed) (depth : Nat) :
    Bank.map (frame.coordinate depth) (frame.original.take depth).bank = (frame.current.take depth).bank := by
  rw [← cutPull_bank frame.original frame.table frame.snapshot rfl depth]
  dsimp only [InstantiationFrame.coordinate]
  rw [Bank.map_map]
  unfold Bank.map
  calc
    _ = List.map id _ := by
      apply List.map_congr_left
      intro event _
      cases event with
      | mk release value =>
          exact congrArg (Event.mk release)
            ((frame.original.cutPullEquivAt frame.table frame.snapshot rfl depth).symm_apply_apply value)
    _ = _ := List.map_id _

theorem InstantiationFrame.coordinate_query {source target : Context} {code : Code}
    {formed : Formed target code} (frame : InstantiationFrame (source := source) formed)
    (depth endpoint : Nat) :
    ((frame.original.take depth).bank.query endpoint).map (frame.coordinate depth) =
      (frame.current.take depth).bank.query endpoint := by
  rw [← Bank.query_map, frame.coordinate_bank]

theorem InstantiationFrame.coordinate_release {source target : Context} {code : Code}
    {formed : Formed target code} (frame : InstantiationFrame (source := source) formed)
    (depth : Nat) (reference : CutRef frame.original depth) :
    (frame.current.take depth).release (frame.coordinate depth reference) =
      (frame.original.take depth).release reference := by
  apply Nat.le_antisymm
  · apply ((frame.current.take depth).mem_query_iff _ _).mp
    rw [← frame.coordinate_query]
    exact List.mem_map.mpr ⟨reference, (frame.original.take depth).mem_query reference, rfl⟩
  · have member := (frame.current.take depth).mem_query (frame.coordinate depth reference)
    rw [← frame.coordinate_query] at member
    obtain ⟨other, present, same⟩ := List.mem_map.mp member
    have originals := (frame.coordinate depth).injective same
    cases originals
    exact ((frame.original.take depth).mem_query_iff _ _).mp present

theorem cutPull_restrict {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (table : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot table snapshot = original) {m n : Nat} (bounded : m ≤ n)
      (token : CutRef (supplied.substAt table snapshot same) n),
      supplied.cutPullEquivAt table snapshot same m
          ((supplied.substAt table snapshot same).restrictCut m n bounded token) =
        supplied.restrictCut m n bounded (supplied.cutPullEquivAt table snapshot same n token) := by
  induction supplied with
  | done => intros; rfl
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source table snapshot same m n bounded token
      cases m with
      | zero => rfl
      | succ m =>
          cases n with
          | zero => simp at bounded
          | succ n =>
              let E := Scheduled.Site.substEquiv actual.raw table.data.root.raw table.data.image
              let lifted := table.lift family origin annotation
              let sameCode := lifted_code table family origin annotation continuation
              let current := extendAt (table.applyHas annotation) (actual.subst table).formed snapshot token.1
              have related : pullSnapshot lifted current = extendAt annotation actual.formed original (E.symm token.1) := by
                have extended := extendAt_substitution annotation actual.formed table snapshot (E.symm token.1)
                rw [show E (E.symm token.1) = token.1 from E.apply_symm_apply token.1] at extended
                exact extended.trans (congrArg (fun root => extendAt annotation actual.formed root (E.symm token.1)) same)
              let child := (next (E.symm token.1)).substAt lifted current related
              change (⟨E.symm token.1,
                (next (E.symm token.1)).cutPullEquivAt lifted current related m
                  (child.castCodeCutToken sameCode m
                    ((child.castCode sameCode).restrictCut m n
                      (Nat.le_of_succ_le_succ bounded) token.2))⟩ :
                Sigma fun site => ((next site).take m).Token) = _
              rw [castCode_restrict sameCode child, ih (E.symm token.1) lifted current related]
              rfl

theorem InstantiationFrame.coordinate_inverse {source target : Context} {code : Code}
    {formed : Formed target code} (frame : InstantiationFrame (source := source) formed)
    (depth : Nat) (reference : CutRef frame.original depth) :
    (frame.coordinate depth).symm (frame.coordinate depth reference) = reference :=
  (frame.coordinate depth).symm_apply_apply reference

theorem Ref.current_eq_iff {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (first second : Ref frame depth) : first.current = second.current ↔ first = second := by
  constructor
  · intro same
    have originals := (frame.coordinate depth).injective same
    cases first
    cases second
    cases originals
    rfl
  · intro same
    cases same
    rfl

theorem Ref.current_parent {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {m n : Nat}
    (bounded : m ≤ n) (reference : Ref frame n) :
    (reference.parent bounded).current = frame.current.restrictCut m n bounded reference.current := by
  apply (frame.coordinate m).symm.injective
  simpa only [Ref.current, Ref.parent, InstantiationFrame.coordinate, InstantiationFrame.current,
    Supplied.subst, Equiv.symm_symm, Equiv.apply_symm_apply] using
      (cutPull_restrict frame.original frame.table frame.snapshot rfl bounded reference.current).symm

theorem Ref.parent_id {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (reference : Ref frame depth) : reference.parent le_rfl = reference := by
  cases reference
  exact congrArg Ref.mk (frame.original.restrictCut_id _ _)

theorem Ref.parent_comp {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {l m n : Nat}
    (first : l ≤ m) (second : m ≤ n) (reference : Ref frame n) :
    (reference.parent second).parent first = reference.parent (first.trans second) :=
  congrArg Ref.mk (frame.original.restrictCut_comp l m n first second reference.original)

theorem Ref.snapshot_pull {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (reference : Ref frame depth) :
    pullSnapshot (Supplied.prefixTable formed frame.table depth) reference.currentSnapshot =
      reference.originalSnapshot := by
  simpa only [Ref.currentSnapshot, Ref.originalSnapshot, Ref.current,
    InstantiationFrame.current, InstantiationFrame.coordinate, Supplied.subst, Equiv.symm_symm,
    Equiv.apply_symm_apply]
    using cutSnapshot_pull frame.original frame.table frame.snapshot rfl depth reference.current

theorem Ref.formation_pull {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (reference : Ref frame depth) :
    (Supplied.prefixTable formed frame.table depth).targetFormed = reference.originalFormation :=
  congrArg LawfulPackets.formed reference.snapshot_pull

def Ref.originalPacket {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat} {expression origin : Expr}
    (reference : Ref frame depth)
    (read : Has (code.prefixContext target depth) expression (.value .ordinal origin)) : Packet .ordinal :=
  reference.originalSnapshot.eval read

def Ref.currentPacket {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat} {expression origin : Expr}
    (reference : Ref frame depth)
    (read : Has (code.prefixContext target depth) expression (.value .ordinal origin)) : Packet .ordinal :=
  reference.currentSnapshot.eval ((Supplied.prefixTable formed frame.table depth).applyHas read)

theorem Ref.packet {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat} {expression origin : Expr}
    (reference : Ref frame depth)
    (read : Has (code.prefixContext target depth) expression (.value .ordinal origin)) :
    reference.currentPacket read = reference.originalPacket read := by
  have evaluated := apply_snapshot_eval (Supplied.prefixTable formed frame.table depth)
    reference.currentSnapshot read
  change reference.currentPacket read =
    (pullSnapshot (Supplied.prefixTable formed frame.table depth) reference.currentSnapshot).eval read at evaluated
  exact evaluated.trans (congrArg (fun snapshot => snapshot.eval read) reference.snapshot_pull)

theorem Ref.descriptor {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat} {expression origin : Expr}
    (reference : Ref frame depth)
    (read : Has (code.prefixContext target depth) expression (.value .ordinal origin)) :
    (reference.currentPacket read).1 = (reference.originalPacket read).1 :=
  congrArg Sigma.fst (reference.packet read)

theorem Ref.child_index {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat} {expression origin : Expr}
    (reference : Ref frame depth)
    (read : Has (code.prefixContext target depth) expression (.value .ordinal origin)) :
    (reference.currentPacket read).2.val = (reference.originalPacket read).2.val :=
  congrArg (fun packet : Packet .ordinal => packet.2.val) (reference.packet read)

theorem cutPacket_substitution {source target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original)
    (table : TypedSubst source target) (snapshot : LawfulPackets source)
    (same : pullSnapshot table snapshot = original) (depth : Nat)
    (reference : CutRef (supplied.substAt table snapshot same) depth) {expression origin : Expr}
    (read : Has (code.prefixContext target depth) expression (.value .ordinal origin)) :
    (cutSnapshot (supplied.substAt table snapshot same) depth reference).eval
        ((Supplied.prefixTable formed table depth).applyHas read) =
      (cutSnapshot supplied depth (supplied.cutPullEquivAt table snapshot same depth reference)).eval read := by
  have evaluated := apply_snapshot_eval (Supplied.prefixTable formed table depth)
    (cutSnapshot (supplied.substAt table snapshot same) depth reference) read
  change _ = (pullSnapshot (Supplied.prefixTable formed table depth)
    (cutSnapshot (supplied.substAt table snapshot same) depth reference)).eval read at evaluated
  exact evaluated.trans (congrArg (fun snapshot => snapshot.eval read)
    (cutSnapshot_pull supplied table snapshot same depth reference))

/-- Composition compares the two concrete paths through their one common original. -/
theorem composition_coordinate {source middle target : Context} {code : Code} {formed : Formed target code}
    (first : TypedSubst source middle) (second : TypedSubst middle target) (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot second (pullSnapshot first snapshot)))
    (depth : Nat) (reference : CutRef supplied depth) :
    supplied.substCutComparison first second snapshot depth
      ((supplied.cutPullEquivAt (first.comp second) snapshot
        (pullSnapshot_composition_eq first second snapshot) depth).symm reference) =
      ((supplied.subst second (pullSnapshot first snapshot)).cutPullEquivAt first snapshot rfl depth).symm
        ((supplied.cutPullEquivAt second (pullSnapshot first snapshot) rfl depth).symm reference) := by
  change
    (((supplied.subst second (pullSnapshot first snapshot)).cutPullEquivAt first snapshot rfl depth).trans
      (supplied.cutPullEquivAt second (pullSnapshot first snapshot) rfl depth)).symm
        ((supplied.cutPullEquivAt (first.comp second) snapshot
          (pullSnapshot_composition_eq first second snapshot) depth)
          ((supplied.cutPullEquivAt (first.comp second) snapshot
            (pullSnapshot_composition_eq first second snapshot) depth).symm reference)) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem composition_packet {source middle target : Context} {code : Code} {formed : Formed target code}
    (first : TypedSubst source middle) (second : TypedSubst middle target) (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot second (pullSnapshot first snapshot)))
    (depth : Nat) (reference : CutRef supplied depth) {expression origin : Expr}
    (read : Has (code.prefixContext target depth) expression (.value .ordinal origin)) :
    let direct := (supplied.cutPullEquivAt (first.comp second) snapshot
      (pullSnapshot_composition_eq first second snapshot) depth).symm reference
    let successive := ((supplied.subst second (pullSnapshot first snapshot)).cutPullEquivAt
      first snapshot rfl depth).symm
        ((supplied.cutPullEquivAt second (pullSnapshot first snapshot) rfl depth).symm reference)
    (cutSnapshot (supplied.substComposite first second snapshot) depth direct).eval
        ((Supplied.prefixTable formed (first.comp second) depth).applyHas read) =
      (cutSnapshot (supplied.substTwice first second snapshot) depth successive).eval
        ((Supplied.prefixTable (formed.subst second) first depth).applyHas
          ((Supplied.prefixTable formed second depth).applyHas read)) := by
  dsimp only
  have direct := cutPacket_substitution supplied (first.comp second) snapshot
    (pullSnapshot_composition_eq first second snapshot) depth
    ((supplied.cutPullEquivAt (first.comp second) snapshot
      (pullSnapshot_composition_eq first second snapshot) depth).symm reference) read
  have outer := cutPacket_substitution (supplied.subst second (pullSnapshot first snapshot)) first snapshot rfl depth
    (((supplied.subst second (pullSnapshot first snapshot)).cutPullEquivAt first snapshot rfl depth).symm
      ((supplied.cutPullEquivAt second (pullSnapshot first snapshot) rfl depth).symm reference))
    ((Supplied.prefixTable formed second depth).applyHas read)
  have inner := cutPacket_substitution supplied second (pullSnapshot first snapshot) rfl depth
    ((supplied.cutPullEquivAt second (pullSnapshot first snapshot) rfl depth).symm reference) read
  simp only [Equiv.apply_symm_apply] at direct outer inner
  exact direct.trans (outer.trans inner).symm

/-- The actual identity instantiation is the identity at every retained cut
after its canonical structural comparison, including cuts with no full token. -/
theorem identity_coordinate {target : Context} {code : Code} {formed : Formed target code}
    (contextFormed : CtxOK target) (snapshot : LawfulPackets target) (supplied : Supplied formed snapshot)
    (aligned : snapshot.formed = contextFormed) (depth : Nat) (reference : CutRef supplied depth) :
    supplied.cutPullEquivAt (TypedSubst.id contextFormed) snapshot
        ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned) depth
        ((supplied.cutPullEquivAt (TypedSubst.id contextFormed) snapshot
          ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned) depth).symm reference) = reference :=
  (supplied.cutPullEquivAt (TypedSubst.id contextFormed) snapshot
    ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned) depth).apply_symm_apply reference

theorem identity_packet {target : Context} {code : Code} {formed : Formed target code}
    (contextFormed : CtxOK target) (snapshot : LawfulPackets target) (supplied : Supplied formed snapshot)
    (aligned : snapshot.formed = contextFormed) (depth : Nat)
    (reference : CutRef (supplied.substIdentity contextFormed snapshot aligned) depth) {expression origin : Expr}
    (read : Has (code.prefixContext target depth) expression (.value .ordinal origin)) :
    (cutSnapshot (supplied.substIdentity contextFormed snapshot aligned) depth reference).eval
        ((Supplied.prefixTable formed (TypedSubst.id contextFormed) depth).applyHas read) =
      (cutSnapshot supplied depth
        (supplied.cutPullEquivAt (TypedSubst.id contextFormed) snapshot
          ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned) depth reference)).eval read :=
  cutPacket_substitution supplied (TypedSubst.id contextFormed) snapshot
    ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned) depth reference read

theorem identity_formation_iff {ctx : Context} (selected : CtxOK ctx) (snapshot : LawfulPackets ctx) :
    pullSnapshot (TypedSubst.id selected) snapshot = snapshot ↔ snapshot.formed = selected :=
  pullSnapshot_identity_iff selected snapshot

def ParentVector.currentAt {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {m n q : Nat}
    (view : ParentVector frame m n q) (index : Fin q) : CutRef frame.current m :=
  (view.parents index).current

theorem ParentVector.ownParents_current {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {m n : Nat}
    (bounded : m ≤ n) (point : Ref frame n) (q : Nat) (index : Fin q) :
    (ParentVector.ownParents bounded point q).currentAt index =
      frame.current.restrictCut m n bounded point.current := point.current_parent bounded

theorem ParentVector.alias_iff {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {m n q : Nat}
    (view : ParentVector frame m n q) (first second : Fin q) :
    view.currentAt first = view.currentAt second ↔ view.parents first = view.parents second :=
  Ref.current_eq_iff _ _

def ChildParentVector.currentAt {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {m n : Nat} {expression origin : Expr}
    {read : Has (code.prefixContext target n) expression (.value .ordinal origin)}
    (view : ChildParentVector frame m n read)
    (index : Fin (view.point.currentPacket read).2.val) : CutRef frame.current m :=
  (view.parents (Fin.cast (view.point.child_index read) index)).current

theorem ChildParentVector.currentAt_original {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {m n : Nat} {expression origin : Expr}
    {read : Has (code.prefixContext target n) expression (.value .ordinal origin)}
    (view : ChildParentVector frame m n read)
    (index : Fin (view.point.originalPacket read).2.val) :
    view.currentAt (Fin.cast (view.point.child_index read).symm index) = (view.parents index).current := by
  simp [ChildParentVector.currentAt, Fin.cast_cast]

/- These destructors accept the actual raw call index. They do not replace a
Type-valued formation presentation with a chosen equivalent one. -/
def headProgram {ctx : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    {formed : Formed ctx (.call family origin producer continuation)}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) :
    Scheduled.Program ctx family origin :=
  match supplied with | .call _ _ _ _ actual _ _ => actual

def headAnnotation {ctx : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    (formed : Formed ctx (.call family origin producer continuation)) :
    Has ctx origin (.read family.domain) :=
  match formed with | .call annotation _ _ => annotation

def tailFormation {ctx : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    (formed : Formed ctx (.call family origin producer continuation)) :
    Formed (ctx ++ [⟨family, origin⟩]) continuation :=
  match formed with | .call _ _ body => body

def tailPlan {ctx : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    {formed : Formed ctx (.call family origin producer continuation)}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (site : Scheduled.Site (headProgram supplied).raw) :
    Supplied (tailFormation formed)
      (extendAt (headAnnotation formed) (headProgram supplied).formed snapshot site) := by
  cases supplied with
  | call annotation prescribed body original actual compatible next => exact next site

theorem headProgram_substitution {source target : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    {formed : Formed target (.call family origin producer continuation)}
    {original : LawfulPackets target} (supplied : Supplied formed original)
    (table : TypedSubst source target) (snapshot : LawfulPackets source)
    (same : pullSnapshot table snapshot = original) :
    headProgram (supplied.substAt table snapshot same) = (headProgram supplied).subst table := by
  cases supplied
  rfl

def headSiteCoordinate {source target : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    {formed : Formed target (.call family origin producer continuation)}
    {original : LawfulPackets target} (supplied : Supplied formed original)
    (table : TypedSubst source target) (snapshot : LawfulPackets source)
    (same : pullSnapshot table snapshot = original) :
    Scheduled.Site (headProgram supplied).raw ≃
      Scheduled.Site (headProgram (supplied.substAt table snapshot same)).raw :=
  (Scheduled.Site.substEquiv (headProgram supplied).raw table.data.root.raw table.data.image).trans
    (Equiv.cast (congrArg Scheduled.Site
      (congrArg Scheduled.Program.raw (headProgram_substitution supplied table snapshot same)))).symm

private theorem indices_symm_cast {first second : Scheduled.Code} (same : first = second)
    (site : Scheduled.Site second) :
    ((Equiv.cast (congrArg Scheduled.Site same)).symm site).captureIndices = site.captureIndices := by
  cases same
  rfl

theorem headSiteCoordinate_captures {source target : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    {formed : Formed target (.call family origin producer continuation)}
    {original : LawfulPackets target} (supplied : Supplied formed original)
    (table : TypedSubst source target) (snapshot : LawfulPackets source)
    (same : pullSnapshot table snapshot = original) (site : Scheduled.Site (headProgram supplied).raw) :
    (headSiteCoordinate supplied table snapshot same site).captureIndices = site.captureIndices := by
  exact (indices_symm_cast
    (congrArg Scheduled.Program.raw (headProgram_substitution supplied table snapshot same))
    (Scheduled.Site.substEquiv (headProgram supplied).raw table.data.root.raw table.data.image site)).trans
      (site.captureIndices_substitution table.data.root.raw table.data.image)

def headSite {ctx : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    {formed : Formed ctx (.call family origin producer continuation)}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (depth : Nat)
    (token : CutRef supplied (depth + 1)) : Scheduled.Site (headProgram supplied).raw := by
  cases supplied
  exact token.1

/-- Every selected live cut uses the same per-call map as the global action. -/
theorem headSite_pull {source target : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    {formed : Formed target (.call family origin producer continuation)}
    {original : LawfulPackets target} (supplied : Supplied formed original)
    (table : TypedSubst source target) (snapshot : LawfulPackets source)
    (same : pullSnapshot table snapshot = original) (depth : Nat)
    (token : CutRef (supplied.substAt table snapshot same) (depth + 1)) :
    headSite supplied depth (supplied.cutPullEquivAt table snapshot same (depth + 1) token) =
      (headSiteCoordinate supplied table snapshot same).symm
        (headSite (supplied.substAt table snapshot same) depth token) := by
  cases supplied
  rfl

theorem headSite_capture_indices {source target : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    {formed : Formed target (.call family origin producer continuation)}
    {original : LawfulPackets target} (supplied : Supplied formed original)
    (table : TypedSubst source target) (snapshot : LawfulPackets source)
    (same : pullSnapshot table snapshot = original) (depth : Nat)
    (token : CutRef (supplied.substAt table snapshot same) (depth + 1)) :
    (headSite (supplied.substAt table snapshot same) depth token).captureIndices =
      (headSite supplied depth (supplied.cutPullEquivAt table snapshot same (depth + 1) token)).captureIndices := by
  have mapped := headSiteCoordinate_captures supplied table snapshot same
    ((headSiteCoordinate supplied table snapshot same).symm
      (headSite (supplied.substAt table snapshot same) depth token))
  rw [Equiv.apply_symm_apply] at mapped
  exact mapped.trans (congrArg Scheduled.Site.captureIndices
    (headSite_pull supplied table snapshot same depth token).symm)

private theorem castCode_heq {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot) :
    HEq (supplied.castCode same) supplied := by
  cases same
  rfl

/-- Every current head selects the substitution of its original stored tail.
This equation applies before any endpoint query, including dead tails. -/
theorem tailPlan_substitution {source target : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    {formed : Formed target (.call family origin producer continuation)}
    {original : LawfulPackets target} (supplied : Supplied formed original)
    (table : TypedSubst source target) (snapshot : LawfulPackets source)
    (same : pullSnapshot table snapshot = original) :
    let changed := supplied.substAt table snapshot same
    let rawEq := congrArg Scheduled.Program.raw (headProgram_substitution supplied table snapshot same)
    ∀ site : Scheduled.Site (headProgram changed).raw,
    ∃ related : pullSnapshot (table.lift family origin (headAnnotation formed))
        (extendAt (table.applyHas (headAnnotation formed)) (headProgram changed).formed snapshot site) =
      extendAt (headAnnotation formed) (headProgram supplied).formed original
        ((Scheduled.Site.substEquiv (headProgram supplied).raw table.data.root.raw table.data.image).symm
          ((Equiv.cast (congrArg Scheduled.Site rawEq)) site)),
    HEq (tailPlan changed site)
      ((tailPlan supplied
        ((Scheduled.Site.substEquiv (headProgram supplied).raw table.data.root.raw table.data.image).symm
          ((Equiv.cast (congrArg Scheduled.Site rawEq)) site))).substAt
        (table.lift family origin (headAnnotation formed))
        (extendAt (table.applyHas (headAnnotation formed)) (headProgram changed).formed snapshot site) related) := by
  dsimp only
  intro site
  cases supplied with
  | call annotation prescribed body original actual compatible next =>
      have related := extendAt_substitution annotation actual.formed table snapshot
        ((Scheduled.Site.substEquiv actual.raw table.data.root.raw table.data.image).symm site)
      rw [Equiv.apply_symm_apply] at related
      have actualRelated := related.trans
        (congrArg (fun root => extendAt annotation actual.formed root
          ((Scheduled.Site.substEquiv actual.raw table.data.root.raw table.data.image).symm site)) same)
      refine ⟨actualRelated, ?_⟩
      dsimp only [tailPlan, headProgram, headAnnotation]
      exact castCode_heq _ _

def suffixCode : Code → Nat → Code
  | .done, _ => .done
  | .call family origin producer body, 0 => .call family origin producer body
  | .call _ _ _ body, depth + 1 => suffixCode body depth

def suffixFormation : {ctx : Context} → {code : Code} → (formed : Formed ctx code) →
    (depth : Nat) → Formed (code.prefixContext ctx depth) (suffixCode code depth)
  | _, _, .done, _ => .done
  | _, _, .call annotation producer body, 0 => .call annotation producer body
  | _, _, .call _ _ body, depth + 1 => suffixFormation body depth

/-- Follow the retained cut's actual sites to its stored suffix, even when that
suffix has no complete token. The result reuses the existing Supplied carrier. -/
def selectedAt : {ctx : Context} → {code : Code} → {formed : Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Supplied formed snapshot) → (depth : Nat) →
      (reference : CutRef supplied depth) →
      Supplied (suffixFormation formed depth) (cutSnapshot supplied depth reference)
  | _, _, _, _, .done snapshot, _, _ => .done snapshot
  | _, _, _, _, .call annotation producer body snapshot actual compatible next, 0, _ =>
      .call annotation producer body snapshot actual compatible next
  | _, _, _, _, .call _ _ _ _ _ _ next, depth + 1, reference =>
      selectedAt (next reference.1) depth reference.2

def Ref.originalPlan {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (reference : Ref frame depth) := selectedAt frame.original depth reference.original

def Ref.currentPlan {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (reference : Ref frame depth) := selectedAt frame.current depth reference.current

private theorem selectedAt_castCode {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot)
    (depth : Nat) (reference : CutRef (supplied.castCode same) depth) :
    HEq (selectedAt (supplied.castCode same) depth reference)
      (selectedAt supplied depth (supplied.castCodeCutToken same depth reference)) := by
  cases same
  rfl

private theorem substAt_source_cast {source other target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (contexts : source = other) (table : TypedSubst source target)
    (snapshot : LawfulPackets source) (supplied : Supplied formed original)
    (same : pullSnapshot table snapshot = original) :
    HEq (supplied.substAt (cast (congrArg (fun ctx => TypedSubst ctx target) contexts) table)
      (cast (congrArg LawfulPackets contexts) snapshot) ((pull_cast contexts table snapshot).trans same))
      (supplied.substAt table snapshot same) := by
  cases contexts
  rfl

private theorem substAt_snapshot_heq {source target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) (table : TypedSubst source target)
    {first second : LawfulPackets source} (snapshots : first = second)
    (sameFirst : pullSnapshot table first = original) (sameSecond : pullSnapshot table second = original) :
    HEq (supplied.substAt table first sameFirst) (supplied.substAt table second sameSecond) := by
  cases snapshots
  rfl

theorem selectedAt_substitution {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (table : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot table snapshot = original) (depth : Nat)
      (reference : CutRef (supplied.substAt table snapshot same) depth),
      HEq (selectedAt (supplied.substAt table snapshot same) depth reference)
        ((selectedAt supplied depth (supplied.cutPullEquivAt table snapshot same depth reference)).substAt
          (Supplied.prefixTable formed table depth)
          (cutSnapshot (supplied.substAt table snapshot same) depth reference)
          (cutSnapshot_pull supplied table snapshot same depth reference)) := by
  induction supplied with
  | done => intros; rfl
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source table snapshot same depth reference
      cases depth with
      | zero => rfl
      | succ depth =>
          let E := Scheduled.Site.substEquiv actual.raw table.data.root.raw table.data.image
          let lifted := table.lift family origin annotation
          let sameCode := lifted_code table family origin annotation continuation
          let current := extendAt (table.applyHas annotation) (actual.subst table).formed snapshot reference.1
          have related : pullSnapshot lifted current = extendAt annotation actual.formed original (E.symm reference.1) := by
            have extended := extendAt_substitution annotation actual.formed table snapshot (E.symm reference.1)
            rw [show E (E.symm reference.1) = reference.1 from E.apply_symm_apply reference.1] at extended
            exact extended.trans (congrArg (fun root => extendAt annotation actual.formed root (E.symm reference.1)) same)
          let child := (next (E.symm reference.1)).substAt lifted current related
          let sameContext := congrArg (fun raw => raw.prefixContext
            (source ++ [⟨family, origin.subst table.data.root.raw table.data.image⟩]) depth) sameCode
          have childLaw := ih (E.symm reference.1) lifted current related depth
            (child.castCodeCutToken sameCode depth reference.2)
          have castLaw := substAt_source_cast sameContext (Supplied.prefixTable body lifted depth)
            (cutSnapshot child depth (child.castCodeCutToken sameCode depth reference.2))
            (selectedAt (next (E.symm reference.1)) depth
              ((next (E.symm reference.1)).cutPullEquivAt lifted current related depth
                (child.castCodeCutToken sameCode depth reference.2)))
            (cutSnapshot_pull (next (E.symm reference.1)) lifted current related depth
              (child.castCodeCutToken sameCode depth reference.2))
          change HEq (selectedAt (child.castCode sameCode) depth reference.2)
            ((selectedAt (next (E.symm reference.1)) depth
              ((next (E.symm reference.1)).cutPullEquivAt lifted current related depth
                (child.castCodeCutToken sameCode depth reference.2))).substAt
              (cast (congrArg (fun ctx => TypedSubst ctx
                (continuation.prefixContext (target ++ [⟨family, origin⟩]) depth)) sameContext)
                (Supplied.prefixTable body lifted depth))
              (cutSnapshot (child.castCode sameCode) depth reference.2) _)
          refine (selectedAt_castCode sameCode child depth reference.2).trans
            (childLaw.trans (castLaw.symm.trans ?_))
          exact substAt_snapshot_heq _ _ (cutSnapshot_castCode sameCode child depth reference.2) _ _

/-- A retained reference retrieves the actual paired suffix at its whole prefix.
Head and tail constructor laws can therefore be applied at that selected cut. -/
private theorem selectedAt_subst_reference {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) (depth : Nat)
    (first second : CutRef supplied depth) (references : first = second) {source : Context}
    (table : TypedSubst source (code.prefixContext target depth)) (snapshot : LawfulPackets source)
    (sameFirst : pullSnapshot table snapshot = cutSnapshot supplied depth first)
    (sameSecond : pullSnapshot table snapshot = cutSnapshot supplied depth second) :
    HEq ((selectedAt supplied depth first).substAt table snapshot sameFirst)
      ((selectedAt supplied depth second).substAt table snapshot sameSecond) := by
  cases references
  rfl

theorem Ref.plan_substitution {source target : Context} {code : Code} {formed : Formed target code}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (reference : Ref frame depth) :
    HEq reference.currentPlan
      (reference.originalPlan.substAt (Supplied.prefixTable formed frame.table depth)
        reference.currentSnapshot reference.snapshot_pull) := by
  have selected := selectedAt_substitution frame.original frame.table frame.snapshot rfl depth reference.current
  exact selected.trans (selectedAt_subst_reference frame.original depth
    (frame.original.cutPullEquivAt frame.table frame.snapshot rfl depth reference.current)
    reference.original
    ((frame.original.cutPullEquivAt frame.table frame.snapshot rfl depth).apply_symm_apply reference.original)
    _ _ _ _)

end Minerva.Affect.DependentCode.Nested.OwnerView

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.CutRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.CutRef

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.cutSnapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.cutSnapshot

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.current

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.coordinate

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.current

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.parent

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.originalSnapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.originalSnapshot

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.currentSnapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.currentSnapshot

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.ownParents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.ownParents

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.originalFormation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.originalFormation

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.cutSnapshot_pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.cutSnapshot_pull

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.cutPull_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.cutPull_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.coordinate_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.coordinate_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.coordinate_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.coordinate_query

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.coordinate_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.coordinate_release

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.cutPull_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.cutPull_restrict

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.coordinate_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.coordinate_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.current_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.current_eq_iff

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.current_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.current_parent

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.parent_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.parent_id

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.parent_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.parent_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.snapshot_pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.snapshot_pull

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.formation_pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.formation_pull

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.originalPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.originalPacket

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.currentPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.currentPacket

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.packet

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.descriptor

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.child_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.child_index

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.cutPacket_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.cutPacket_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.composition_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.composition_coordinate

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.composition_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.composition_packet

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.identity_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.identity_packet

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.identity_formation_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.identity_formation_iff

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.currentAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.currentAt

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.ownParents_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.ownParents_current

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.alias_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.alias_iff

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.currentAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.currentAt

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.currentAt_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.currentAt_original

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.headProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.headProgram

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.headAnnotation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.headAnnotation

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.tailFormation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.tailFormation

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.tailPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.tailPlan

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.headProgram_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.headProgram_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.headSiteCoordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.headSiteCoordinate

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.headSiteCoordinate_captures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.headSiteCoordinate_captures

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.headSite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.headSite

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.headSite_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.headSite_pull

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.headSite_capture_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.headSite_capture_indices

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.tailPlan_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.tailPlan_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.suffixCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.suffixCode

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.suffixFormation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.suffixFormation

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.selectedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.selectedAt

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.originalPlan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.originalPlan

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.currentPlan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.currentPlan

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.selectedAt_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.selectedAt_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.plan_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.plan_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.identity_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.identity_coordinate
