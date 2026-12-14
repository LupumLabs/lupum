import Minerva.Affect.DependentCode.InterpretationSubstitution

/-! Logical packet controls for derived environment substitution; no native outcomes. -/

namespace Minerva.Affect.DependentCode.InterpretationSubstitutionExamples

private abbrev origin : Expr := .pack .ordinal .root (.field 0)
private abbrev mappedOrigin : Expr := .pack .ordinal .root (.ordinalLast .root)
private abbrev target : Context := [⟨.ordinal, .root⟩]
private abbrev source : Context := target ++ [⟨.bits, origin⟩]
private def targetFormed : CtxOK target := .append .nil .root
private def sourceFormed : CtxOK source :=
  .append targetFormed (.pack .root (.field rfl .root))

private def computedData : ScopedSubst source.length target.length where
  root := ⟨.root, rfl⟩
  images := [⟨.ordinalLast .root, rfl⟩]
  length := rfl

private def computed : TypedSubst source target where
  data := computedData
  sourceFormed := sourceFormed
  targetFormed := targetFormed
  rootTyping := .root
  fieldTyping j f r lookup := by
    cases j with
    | zero =>
      change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
      cases Option.some.inj lookup
      exact .ordinalLast .root
    | succ j => simp [target] at lookup

private def targetField : Has target (.field 0) (.value .ordinal .root) := .field rfl .root
private def targetRead : Has target origin (.read (.packet .ordinal)) :=
  .pack .root targetField
private abbrev bits : Expr := .bitsPattern origin (.bit true) (.bit false)
private def targetBits : Has target bits (.value .bits origin) :=
  .bitsPattern targetRead (.bit true) (.bit false)
private def sourceField : Has source (.field 0) (.value .ordinal .root) := .field rfl .root

private def sourceEnv : BareEnv source Unit where
  root _ := 1
  packet f j r lookup _ := by
    cases j with
    | zero =>
      cases f with
      | ordinal => exact ⟨(1 : Fin 3), (0 : Fin 3)⟩
      | bits => simp [source, target] at lookup
    | succ j =>
      cases j with
      | zero =>
        cases f with
        | ordinal => simp [source, target] at lookup
        | bits => exact ⟨⟨(1 : Fin 3), (0 : Fin 3)⟩, fun _ => true⟩
      | succ j => simp [source, target] at lookup

private theorem source_lookup (f : Family) (j : Nat) (r : Expr)
    (lookup : source[j]? = some ⟨f, r⟩) :
    (f = .ordinal ∧ j = 0 ∧ r = .root) ∨ (f = .bits ∧ j = 1 ∧ r = origin) := by
  cases j with
  | zero =>
    change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
    have same := Option.some.inj lookup
    exact Or.inl ⟨(congrArg FieldDecl.family same).symm, rfl,
      (congrArg FieldDecl.origin same).symm⟩
  | succ j =>
    cases j with
    | zero =>
      change some (⟨.bits, origin⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
      have same := Option.some.inj lookup
      exact Or.inr ⟨(congrArg FieldDecl.family same).symm, rfl,
        (congrArg FieldDecl.origin same).symm⟩
    | succ j => simp [source, target] at lookup

private theorem sourceEnv_laws : EnvLaws sourceEnv := by
  constructor
  intro f j r lookup read state
  rcases source_lookup f j r lookup with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · cases read
    rfl
  · cases read with
    | pack read value =>
      cases read
      cases value with
      | field lookup read => rfl

private abbrev pulled := computed.pullEnv sourceEnv
private theorem pulled_laws : EnvLaws pulled := computed.pullEnv_laws sourceEnv sourceEnv_laws

/-- The computed image, rather than the old same-family field, controls the new child width. -/
theorem computed_image_changes_packet_and_child_width :
    EnvLaws sourceEnv ∧ EnvLaws pulled ∧
      evalOperation (computed.applyHas targetField) sourceEnv () =
        evalOperation targetField pulled () ∧
      evalOperation targetField pulled () = (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) ∧
      evalOperation sourceField sourceEnv () = (⟨(1 : Fin 3), (0 : Fin 3)⟩ : Packet .ordinal) ∧
      evalOperation targetField pulled () ≠ evalOperation sourceField sourceEnv () ∧
      (evalOperation targetBits pulled ()).1 = (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) ∧
      (evalOperation targetBits pulled ()).1.2.val + 1 = 3 ∧
      (evalOperation targetBits pulled ()).2 (0 : Fin 3) = true ∧
      (evalOperation targetBits pulled ()).2 (1 : Fin 3) = false ∧
      (evalOperation targetBits pulled ()).2 (2 : Fin 3) = false := by
  refine ⟨sourceEnv_laws, pulled_laws, eval_packet_substitution computed targetField sourceEnv (),
    rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro same
  have wrong := congrArg (fun p : Packet .ordinal => p.2.val) same
  change 2 = 0 at wrong
  cases wrong

private abbrev projected : Expr :=
  .fst (.packet .ordinal) .bool (.pair (.packet .ordinal) .bool origin (.bit false))
private abbrev beta : EqPlan := .fstPair (.packet .ordinal) .bool origin (.bit false)
private def betaTyped : EqDeriv target (.packet .ordinal) projected origin beta :=
  .fstPair targetRead (.bit false)
private abbrev plan : EqPlan :=
  .trans (.packet .ordinal) origin (.refl (.packet .ordinal) origin) (.symm beta)
private def planTyped : EqDeriv target (.packet .ordinal) origin projected plan :=
  .trans (.refl targetRead) (.symm betaTyped)
private def alternativeTyped : EqDeriv target (.packet .ordinal) origin projected (.symm beta) :=
  .symm betaTyped
private def convertedTyped : Has target (.convert .bits origin projected plan bits)
    (.value .bits projected) := .convert targetBits planTyped

/-- Distinct endpoints and plan presentations preserve the same complete substituted packet. -/
theorem conversion_and_alternative_plans_commute :
    origin ≠ projected ∧ plan ≠ .symm beta ∧
      evalOperation (computed.applyHas convertedTyped) sourceEnv () =
        evalOperation convertedTyped pulled () ∧
      evalOperation (computed.applyHas convertedTyped) sourceEnv () =
        evalOperation (computed.applyHas targetBits) sourceEnv () ∧
      evalOperation (computed.applyHas (.convert targetBits alternativeTyped)) sourceEnv () =
        evalOperation (computed.applyHas convertedTyped) sourceEnv () ∧
      (evalOperation (EqDeriv.reads (computed.applyEq planTyped)).1 sourceEnv () =
          evalOperation (EqDeriv.reads planTyped).1 pulled () ∧
        evalOperation (EqDeriv.reads (computed.applyEq planTyped)).2 sourceEnv () =
          evalOperation (EqDeriv.reads planTyped).2 pulled () ∧
        evalOperation (EqDeriv.reads (computed.applyEq planTyped)).1 sourceEnv () =
          evalOperation (EqDeriv.reads (computed.applyEq planTyped)).2 sourceEnv ()) ∧
      (evalOperation (computed.applyHas convertedTyped) sourceEnv ()).1.2.val = 2 ∧
      (evalOperation (computed.applyHas convertedTyped) sourceEnv ()).2 (1 : Fin 3) = false := by
  refine ⟨?_, ?_, eval_packet_substitution computed convertedTyped sourceEnv (), rfl, rfl,
    equality_substitution computed planTyped sourceEnv (), rfl, rfl⟩
  · intro same
    cases same
  · intro same
    cases same

/-- Fibre conversion follows the same actual origin equality and reconstructs the whole packet. -/
theorem origin_cast_and_fibre_reconstruction_commute :
    cast (domain_interpret .bits)
        (evalOperation (Has.originRead (computed.applyHas convertedTyped)) sourceEnv ()) =
      cast (domain_interpret .bits)
        (evalOperation (Has.originRead convertedTyped) pulled ()) ∧
      cast (congrArg (Family.Child .bits)
          (origin_substitution computed convertedTyped sourceEnv ()))
        (valueInFibre (computed.applyHas convertedTyped) sourceEnv sourceEnv_laws ()) =
        valueInFibre convertedTyped pulled (computed.pullEnv_laws sourceEnv sourceEnv_laws) () ∧
      (⟨cast (domain_interpret .bits)
          (evalOperation (Has.originRead (computed.applyHas convertedTyped)) sourceEnv ()),
        valueInFibre (computed.applyHas convertedTyped) sourceEnv sourceEnv_laws ()⟩ : Packet .bits) =
        evalOperation (computed.applyHas convertedTyped) sourceEnv () ∧
      (⟨cast (domain_interpret .bits)
          (evalOperation (Has.originRead convertedTyped) pulled ()),
        valueInFibre convertedTyped pulled pulled_laws ()⟩ : Packet .bits) =
        evalOperation convertedTyped pulled () ∧
      evalOperation (computed.applyHas targetRead) sourceEnv () =
        evalOperation targetField pulled () ∧
      valueInFibre convertedTyped pulled pulled_laws () (0 : Fin 3) = true ∧
      valueInFibre convertedTyped pulled pulled_laws () (1 : Fin 3) = false ∧
      valueInFibre convertedTyped pulled pulled_laws () (2 : Fin 3) = false := by
  exact ⟨origin_substitution computed convertedTyped sourceEnv (),
    valueInFibre_substitution computed convertedTyped sourceEnv sourceEnv_laws (),
    packet_reconstruct (computed.applyHas convertedTyped) sourceEnv sourceEnv_laws (),
    packet_reconstruct convertedTyped pulled pulled_laws (),
    by
      simpa only [targetRead] using
        pack_substitution (f := .ordinal) computed
          (.root : Has target .root (.read .tri)) targetField sourceEnv (),
    rfl, rfl, rfl⟩

private abbrev wide : Context := source ++ [⟨.ordinal, .root⟩]
private def wideFormed : CtxOK wide := .append sourceFormed .root
private abbrev outerOrdinal : Expr := .ordinalZero (.tri .two)
private abbrev outerOrigin : Expr := .pack .ordinal (.tri .two) outerOrdinal
private abbrev outerBits : Expr := .bitsPattern outerOrigin (.bit false) (.bit true)
private def outerData : ScopedSubst wide.length source.length where
  root := ⟨.tri .two, rfl⟩
  images := [⟨outerOrdinal, rfl⟩, ⟨outerBits, rfl⟩]
  length := rfl
private def outer : TypedSubst wide source where
  data := outerData
  sourceFormed := wideFormed
  targetFormed := sourceFormed
  rootTyping := .tri .two
  fieldTyping j f r lookup := by
    cases j with
    | zero =>
      change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
      cases Option.some.inj lookup
      exact .ordinalZero (.tri .two)
    | succ j =>
      cases j with
      | zero =>
        change some (⟨.bits, origin⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
        cases Option.some.inj lookup
        exact .bitsPattern (.pack (.tri .two) (.ordinalZero (.tri .two)))
          (.bit false) (.bit true)
      | succ j => simp [source, target] at lookup

private def wideEnv : BareEnv wide Unit where
  root _ := 1
  packet f j r lookup _ := by
    cases j with
    | zero =>
      cases f with
      | ordinal => exact ⟨(1 : Fin 3), (0 : Fin 3)⟩
      | bits => simp [wide, source, target] at lookup
    | succ j =>
      cases j with
      | zero =>
        cases f with
        | ordinal => simp [wide, source, target] at lookup
        | bits => exact ⟨⟨(1 : Fin 3), (0 : Fin 3)⟩, fun _ => true⟩
      | succ j =>
        cases j with
        | zero =>
          cases f with
          | ordinal => exact ⟨(1 : Fin 3), (1 : Fin 3)⟩
          | bits => simp [wide, source, target] at lookup
        | succ j => simp [wide, source, target] at lookup

private theorem wideEnv_laws : EnvLaws wideEnv := by
  constructor
  intro f j r lookup read state
  cases j with
  | zero =>
    change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
    cases Option.some.inj lookup
    cases read
    rfl
  | succ j =>
    cases j with
    | zero =>
      change some (⟨.bits, origin⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
      cases Option.some.inj lookup
      cases read with
      | pack read value =>
        cases read
        cases value with
        | field lookup read => rfl
    | succ j =>
      cases j with
      | zero =>
        change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
        cases Option.some.inj lookup
        cases read
        rfl
      | succ j => simp [wide, source, target] at lookup

private abbrev composedEnv := (outer.comp computed).pullEnv wideEnv
private abbrev iteratedEnv := computed.pullEnv (outer.pullEnv wideEnv)

/-- Nonidentity tables of widths three, two and one compose at actual roots and packets. -/
theorem unequal_width_semantic_composition :
    wide.length = 3 ∧ source.length = 2 ∧ target.length = 1 ∧
      EnvLaws wideEnv ∧ EnvLaws composedEnv ∧ EnvLaws iteratedEnv ∧
      composedEnv.root () = iteratedEnv.root () ∧
      composedEnv.packet .ordinal 0 .root rfl () =
        iteratedEnv.packet .ordinal 0 .root rfl () ∧
      evalOperation convertedTyped composedEnv () = evalOperation convertedTyped iteratedEnv () ∧
      evalOperation ((outer.comp computed).applyHas convertedTyped) wideEnv () =
        evalOperation (outer.applyHas (computed.applyHas convertedTyped)) wideEnv () ∧
      wideEnv.root () = (1 : Fin 3) ∧ composedEnv.root () = (2 : Fin 3) ∧
      evalOperation targetField composedEnv () = (⟨(2 : Fin 3), (3 : Fin 4)⟩ : Packet .ordinal) ∧
      (evalOperation convertedTyped composedEnv ()).1.2.val + 1 = 4 ∧
      (evalOperation convertedTyped composedEnv ()).2 (0 : Fin 4) = true ∧
      (evalOperation convertedTyped composedEnv ()).2 (1 : Fin 4) = false ∧
      (evalOperation convertedTyped composedEnv ()).2 (3 : Fin 4) = false := by
  exact ⟨rfl, rfl, rfl, wideEnv_laws, (outer.comp computed).pullEnv_laws wideEnv wideEnv_laws,
    computed.pullEnv_laws (outer.pullEnv wideEnv) (outer.pullEnv_laws wideEnv wideEnv_laws),
    TypedSubst.pullEnv_comp_root outer computed wideEnv (),
    TypedSubst.pullEnv_comp_packet outer computed wideEnv .ordinal 0 .root rfl (),
    eval_substitution_comp outer computed convertedTyped wideEnv (),
    eval_apply_comp outer computed convertedTyped wideEnv (),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def emptyEnv : BareEnv [] Unit where
  root _ := 2
  packet f j r lookup _ := by simp at lookup
private theorem emptyEnv_laws : EnvLaws emptyEnv := by
  constructor
  intro f j r lookup
  simp at lookup

/-- Identity preserves actual packets; the empty context retains its root without inventing fields. -/
theorem semantic_identity_and_empty_context :
    ((TypedSubst.id targetFormed).pullEnv pulled).root () = pulled.root () ∧
      ((TypedSubst.id targetFormed).pullEnv pulled).packet .ordinal 0 .root rfl () =
        pulled.packet .ordinal 0 .root rfl () ∧
      evalOperation convertedTyped ((TypedSubst.id targetFormed).pullEnv pulled) () =
        evalOperation convertedTyped pulled () ∧
      evalOperation ((TypedSubst.id targetFormed).applyHas convertedTyped) pulled () =
        evalOperation convertedTyped pulled () ∧
      EnvLaws ((TypedSubst.id targetFormed).pullEnv pulled) ∧
      EnvLaws emptyEnv ∧
      EnvLaws ((TypedSubst.id (CtxOK.nil : CtxOK [])).pullEnv emptyEnv) ∧
      ((TypedSubst.id (CtxOK.nil : CtxOK [])).pullEnv emptyEnv).root () = (2 : Fin 3) ∧
      evalOperation (.root : Has [] .root (.read .tri))
        ((TypedSubst.id (CtxOK.nil : CtxOK [])).pullEnv emptyEnv) () =
        evalOperation (.root : Has [] .root (.read .tri)) emptyEnv () ∧
      (TypedSubst.id (CtxOK.nil : CtxOK [])).data.images = [] := by
  exact ⟨TypedSubst.pullEnv_id_root targetFormed pulled (),
    TypedSubst.pullEnv_id_packet targetFormed pulled .ordinal 0 .root rfl (),
    eval_substitution_id targetFormed convertedTyped pulled (),
    eval_apply_id targetFormed convertedTyped pulled (),
    (TypedSubst.id targetFormed).pullEnv_laws pulled pulled_laws,
    emptyEnv_laws, (TypedSubst.id CtxOK.nil).pullEnv_laws emptyEnv emptyEnv_laws,
    rfl, eval_substitution_id CtxOK.nil (.root : Has [] .root (.read .tri)) emptyEnv (), rfl⟩

private abbrev liftedSource : Context := source ++ [⟨.bits, mappedOrigin⟩]
private abbrev liftedTarget : Context := target ++ [⟨.bits, origin⟩]
private def lifted : TypedSubst liftedSource liftedTarget :=
  computed.lift .bits origin targetRead
private def targetFresh : Has liftedTarget (.field 1) (.value .bits origin) :=
  .field rfl (Derivation.weaken_append [⟨.bits, origin⟩] targetRead)
private def sourceFresh : Has liftedSource (.field 2) (.value .bits mappedOrigin) :=
  .field rfl
    (Derivation.weaken_append [⟨.bits, mappedOrigin⟩] (computed.applyHas targetRead))

private def liftedEnv : BareEnv liftedSource Unit where
  root _ := 1
  packet f j r lookup _ := by
    cases j with
    | zero =>
      cases f with
      | ordinal => exact ⟨(1 : Fin 3), (0 : Fin 3)⟩
      | bits => simp [liftedSource, source, target] at lookup
    | succ j =>
      cases j with
      | zero =>
        cases f with
        | ordinal => simp [liftedSource, source, target] at lookup
        | bits => exact ⟨⟨(1 : Fin 3), (0 : Fin 3)⟩, fun _ => true⟩
      | succ j =>
        cases j with
        | zero =>
          cases f with
          | ordinal => simp [liftedSource, source, target] at lookup
          | bits => exact ⟨⟨(1 : Fin 3), (2 : Fin 3)⟩,
            fun i => if i.val = 1 then false else true⟩
        | succ j => simp [liftedSource, source, target] at lookup

private theorem liftedEnv_laws : EnvLaws liftedEnv := by
  constructor
  intro f j r lookup read state
  cases j with
  | zero =>
    change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
    cases Option.some.inj lookup
    cases read
    rfl
  | succ j =>
    cases j with
    | zero =>
      change some (⟨.bits, origin⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
      cases Option.some.inj lookup
      cases read with
      | pack read value =>
        cases read
        cases value with
        | field lookup read => rfl
    | succ j =>
      cases j with
      | zero =>
        change some (⟨.bits, mappedOrigin⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
        cases Option.some.inj lookup
        cases read with
        | pack read value =>
          cases read
          cases value with
          | ordinalLast read =>
            cases read
            rfl
      | succ j => simp [liftedSource, source, target] at lookup

/-- The fresh target field evaluates the actual fresh source packet, with its mapped origin. -/
theorem append_lift_evaluates_complete_fresh_packet :
    liftedSource.length = 3 ∧ liftedTarget.length = 2 ∧
      (lifted.applyHas targetFresh).toScoped.raw = .field 2 ∧
      EnvLaws liftedEnv ∧ EnvLaws (lifted.pullEnv liftedEnv) ∧
      evalOperation (lifted.applyHas targetFresh) liftedEnv () =
        evalOperation targetFresh (lifted.pullEnv liftedEnv) () ∧
      evalOperation (lifted.applyHas targetFresh) liftedEnv () =
        evalOperation sourceFresh liftedEnv () ∧
      (evalOperation targetFresh (lifted.pullEnv liftedEnv) ()).1 =
        (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) ∧
      (evalOperation targetFresh (lifted.pullEnv liftedEnv) ()).2 (0 : Fin 3) = true ∧
      (evalOperation targetFresh (lifted.pullEnv liftedEnv) ()).2 (1 : Fin 3) = false ∧
      (evalOperation targetFresh (lifted.pullEnv liftedEnv) ()).2 (2 : Fin 3) = true ∧
      (evalOperation targetFresh (lifted.pullEnv liftedEnv) ()).2 (2 : Fin 3) ≠
        (evalOperation targetBits pulled ()).2 (2 : Fin 3) := by
  exact ⟨rfl, rfl, rfl, liftedEnv_laws, lifted.pullEnv_laws liftedEnv liftedEnv_laws,
    eval_packet_substitution lifted targetFresh liftedEnv (), rfl, rfl, rfl, rfl, rfl,
    by decide⟩

private def wrongEnv : BareEnv target Unit where
  root _ := 1
  packet f j r lookup _ := by
    cases j with
    | zero =>
      cases f with
      | ordinal => exact ⟨(2 : Fin 3), (0 : Fin 4)⟩
      | bits => simp [target] at lookup
    | succ j => simp [target] at lookup

/-- A scoped, typed field still needs its actual packet to have the declared origin. -/
theorem wrong_packet_origin_is_not_lawful :
    (Expr.field 0).Scoped target.length ∧
      Nonempty (Has target (.field 0) (.value .ordinal .root)) ∧
      (evalOperation targetField wrongEnv ()).1 = (2 : Fin 3) ∧
      wrongEnv.root () = (1 : Fin 3) ∧
      ¬ EnvLaws wrongEnv ∧
      ¬ EnvLaws ((TypedSubst.id targetFormed).pullEnv wrongEnv) ∧ EnvLaws pulled := by
  refine ⟨rfl, ⟨targetField⟩, rfl, rfl, ?_, ?_, pulled_laws⟩
  · intro laws
    have wrong := laws.field_origin .ordinal 0 .root rfl .root ()
    have numeral := congrArg Fin.val wrong
    change 2 = 1 at numeral
    cases numeral
  · intro laws
    have wrong := laws.field_origin .ordinal 0 .root rfl .root ()
    have numeral := congrArg Fin.val wrong
    change 2 = 1 at numeral
    cases numeral

end Minerva.Affect.DependentCode.InterpretationSubstitutionExamples

/-- info: 'Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.computed_image_changes_packet_and_child_width' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.computed_image_changes_packet_and_child_width

/-- info: 'Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.conversion_and_alternative_plans_commute' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.conversion_and_alternative_plans_commute

/-- info: 'Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.origin_cast_and_fibre_reconstruction_commute' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.origin_cast_and_fibre_reconstruction_commute

/-- info: 'Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.unequal_width_semantic_composition' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.unequal_width_semantic_composition

/-- info: 'Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.semantic_identity_and_empty_context' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.semantic_identity_and_empty_context

/-- info: 'Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.append_lift_evaluates_complete_fresh_packet' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.append_lift_evaluates_complete_fresh_packet

/-- info: 'Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.wrong_packet_origin_is_not_lawful' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.InterpretationSubstitutionExamples.wrong_packet_origin_is_not_lawful
