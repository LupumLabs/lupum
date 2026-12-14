import Minerva.Affect.ScheduleBank.FiniteProfile
import Minerva.Affect.DependentCode.ScheduledReplay
import Minerva.Affect.DependentCode.NestedSuppliedOccurrences

/-! Finite packet comparisons construct the existing occurrence-indexed inner
table. The capture and insertion annotation are shared. Whole formation records
are neither encoded nor identified; each actual source Program is retained. -/

namespace Minerva.Affect.DependentCode.Nested.Compatibility

open Minerva.Affect.ScheduleBank

variable {ctx : Context} {family : Family} {origin : Expr}
  {firstCode secondCode : Scheduled.Code}

private theorem packets_at_sites (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin firstCode) (snapshot : LawfulPackets ctx)
    (endpoint : Nat) :
    ((siteBank firstCode).query endpoint).map (Scheduled.evalSite producer snapshot.env ()) =
      Scheduled.queryDen producer snapshot.env () endpoint := by
  rw [← Scheduled.compile_correct, ← siteBank_whole annotation producer snapshot, Bank.query_map]
  apply List.map_congr_left
  intro site _
  exact (whole_childAt annotation producer snapshot site).symm

private theorem inserted_eq_of_packet_eq (annotation : Has ctx origin (.read family.domain))
    (first : Scheduled.Formed ctx family origin firstCode)
    (second : Scheduled.Formed ctx family origin secondCode) (snapshot : LawfulPackets ctx)
    (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first snapshot.env () left =
      Scheduled.evalSite second snapshot.env () right) :
    extendAt annotation first snapshot left = extendAt annotation second snapshot right := by
  apply congrArg (extend annotation snapshot)
  have wholeSame := (whole_childAt annotation first snapshot left).trans
    (same.trans (whole_childAt annotation second snapshot right).symm)
  exact eq_of_heq (Sigma.mk.inj wholeSame).2

open scoped Classical in
private theorem inserted_member_of_packets (annotation : Has ctx origin (.read family.domain))
    (first : Scheduled.Formed ctx family origin firstCode)
    (second : Scheduled.Formed ctx family origin secondCode) (snapshot : LawfulPackets ctx)
    (endpoint : Nat)
    (same : (Scheduled.queryDen first snapshot.env () endpoint).toFinset =
      (Scheduled.queryDen second snapshot.env () endpoint).toFinset)
    (output : LawfulPackets (ctx ++ [⟨family, origin⟩]))
    (member : output ∈ queryDen (.call annotation first .done) snapshot endpoint) :
    output ∈ queryDen (.call annotation second .done) snapshot endpoint := by
  classical
  rw [← query_one_call] at member ⊢
  obtain ⟨left, retained, rfl⟩ := List.mem_map.mp member
  have packet : Scheduled.evalSite first snapshot.env () left ∈
      Scheduled.queryDen first snapshot.env () endpoint := by
    rw [← packets_at_sites annotation first snapshot endpoint]
    exact List.mem_map.mpr ⟨left, retained, rfl⟩
  have other := (List.toFinset.ext_iff.mp same _).mp packet
  rw [← packets_at_sites annotation second snapshot endpoint] at other
  obtain ⟨right, retained, equal⟩ := List.mem_map.mp other
  exact List.mem_map.mpr
    ⟨right, retained, inserted_eq_of_packet_eq annotation second first snapshot right left equal⟩

open scoped Classical in
private theorem packet_member_of_inserted (annotation : Has ctx origin (.read family.domain))
    (first : Scheduled.Formed ctx family origin firstCode)
    (second : Scheduled.Formed ctx family origin secondCode) (snapshot : LawfulPackets ctx)
    (endpoint : Nat)
    (same : (queryDen (.call annotation first .done) snapshot endpoint).toFinset =
      (queryDen (.call annotation second .done) snapshot endpoint).toFinset)
    (packet : Packet family) (member : packet ∈ Scheduled.queryDen first snapshot.env () endpoint) :
    packet ∈ Scheduled.queryDen second snapshot.env () endpoint := by
  classical
  rw [← packets_at_sites annotation first snapshot endpoint] at member
  obtain ⟨left, retained, rfl⟩ := List.mem_map.mp member
  have output : extendAt annotation first snapshot left ∈
      queryDen (.call annotation first .done) snapshot endpoint := by
    rw [← query_one_call]
    exact List.mem_map.mpr ⟨left, retained, rfl⟩
  have other := (List.toFinset.ext_iff.mp same _).mp output
  rw [← query_one_call] at other
  obtain ⟨right, retained, equal⟩ := List.mem_map.mp other
  have packets := congrArg (fun result : LawfulPackets (ctx ++ [⟨family, origin⟩]) =>
    result.lookup family ctx.length origin (by simp)) equal
  rw [extendAt_packet, extendAt_packet] at packets
  rw [← packets_at_sites annotation second snapshot endpoint]
  exact List.mem_map.mpr ⟨right, retained, packets⟩

open scoped Classical in
/-- Reflection is local to this same snapshot and annotation. Both insertions
reuse snapshot.formed; no general equality of Type-valued certificates is used. -/
theorem one_call_support_iff_packets (annotation : Has ctx origin (.read family.domain))
    (first : Scheduled.Formed ctx family origin firstCode)
    (second : Scheduled.Formed ctx family origin secondCode) (snapshot : LawfulPackets ctx)
    (endpoint : Nat) :
    (queryDen (.call annotation first .done) snapshot endpoint).toFinset =
        (queryDen (.call annotation second .done) snapshot endpoint).toFinset ↔
      (Scheduled.queryDen first snapshot.env () endpoint).toFinset =
        (Scheduled.queryDen second snapshot.env () endpoint).toFinset := by
  classical
  constructor
  · intro same
    apply List.toFinset.ext
    intro packet
    exact ⟨packet_member_of_inserted annotation first second snapshot endpoint same packet,
      packet_member_of_inserted annotation second first snapshot endpoint same.symm packet⟩
  · intro same
    apply List.toFinset.ext
    intro output
    exact ⟨inserted_member_of_packets annotation first second snapshot endpoint same output,
      inserted_member_of_packets annotation second first snapshot endpoint same.symm output⟩

/-- The checker evaluates both actual source banks at the fixed capture and
compares every dependent packet coordinate through the existing injective encoding. -/
def checkHead (_annotation : Has ctx origin (.read family.domain))
    (prescribed : Scheduled.Formed ctx family origin firstCode) (snapshot : LawfulPackets ctx)
    (actual : Scheduled.Program ctx family origin) : Bool :=
  Bank.checkSupportBy (Scheduled.Replay.packetEncoding family)
    (Scheduled.compile actual.formed snapshot.env ()) (Scheduled.compile prescribed snapshot.env ())

theorem checkHead_iff (annotation : Has ctx origin (.read family.domain))
    (prescribed : Scheduled.Formed ctx family origin firstCode) (snapshot : LawfulPackets ctx)
    (actual : Scheduled.Program ctx family origin) :
    checkHead annotation prescribed snapshot actual = true ↔ HeadCompatible annotation prescribed snapshot actual := by
  classical
  rw [checkHead, Bank.checkSupportBy_iff _ (Scheduled.Replay.packetEncoding_injective family)]
  constructor
  · intro same endpoint
    apply (one_call_support_iff_packets annotation actual.formed prescribed snapshot endpoint).mpr
    simpa only [Scheduled.compile_correct] using same endpoint
  · intro same endpoint
    simpa only [Scheduled.compile_correct] using
      (one_call_support_iff_packets annotation actual.formed prescribed snapshot endpoint).mp (same endpoint)

section Inner

variable {outerFamily innerFamily : Family} {outerOrigin innerOrigin : Expr}
  {outerCode innerCode : Scheduled.Code}
  (outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain))
  (outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode)
  (innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain))
  (prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode)
  (snapshot : LawfulPackets ctx)

/-- Every original outer position is checked, including equal-valued parents. -/
def checkSources (sources : (site : Scheduled.Site outerCode) →
    Scheduled.Program (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin) : Bool :=
  (Scheduled.sites outerCode).all fun site =>
    checkHead innerAnnotation prescribed (extendAt outerAnnotation outerProducer snapshot site) (sources site)

theorem checkSources_iff (sources : (site : Scheduled.Site outerCode) →
    Scheduled.Program (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin) :
    checkSources outerAnnotation outerProducer innerAnnotation prescribed snapshot sources = true ↔
      ∀ site, HeadCompatible innerAnnotation prescribed
        (extendAt outerAnnotation outerProducer snapshot site) (sources site) := by
  simp only [checkSources, List.all_eq_true]
  constructor
  · intro accepted site
    exact (checkHead_iff _ _ _ _).mp (accepted site (Scheduled.mem_sites site))
  · intro compatible site _
    exact (checkHead_iff _ _ _ _).mpr (compatible site)

/-- Acceptance constructs the existing InnerTable with the supplied source
function untouched. Rejection is incompatibility, not raw-source admission failure. -/
def certify (sources : (site : Scheduled.Site outerCode) →
    Scheduled.Program (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin) :
    Option (InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :=
  if accepted : checkSources outerAnnotation outerProducer innerAnnotation prescribed snapshot sources = true then
    some { source := sources
           compatible := (checkSources_iff outerAnnotation outerProducer innerAnnotation prescribed snapshot sources).mp
             accepted }
  else none

theorem certify_source (sources : (site : Scheduled.Site outerCode) →
    Scheduled.Program (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (accepted : certify outerAnnotation outerProducer innerAnnotation prescribed snapshot sources = some table) :
    table.source = sources := by
  unfold certify at accepted
  split at accepted
  · exact congrArg InnerTable.source (Option.some.inj accepted).symm
  · cases accepted

theorem certify_some_iff (sources : (site : Scheduled.Site outerCode) →
    Scheduled.Program (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin) :
    (∃ table, certify outerAnnotation outerProducer innerAnnotation prescribed snapshot sources = some table) ↔
      ∀ site, HeadCompatible innerAnnotation prescribed
        (extendAt outerAnnotation outerProducer snapshot site) (sources site) := by
  rw [← checkSources_iff]
  unfold certify
  split
  next accepted => exact ⟨fun _ => accepted, fun _ => ⟨_, rfl⟩⟩
  next rejected =>
    constructor
    · rintro ⟨_, impossible⟩
      cases impossible
    · intro accepted
      exact False.elim (rejected accepted)

theorem certify_existing (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :
    certify outerAnnotation outerProducer innerAnnotation prescribed snapshot table.source = some table := by
  have accepted := (checkSources_iff outerAnnotation outerProducer innerAnnotation prescribed snapshot table.source).mpr
    table.compatible
  rw [certify, dif_pos accepted]

theorem certify_none_iff (sources : (site : Scheduled.Site outerCode) →
    Scheduled.Program (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin) :
    certify outerAnnotation outerProducer innerAnnotation prescribed snapshot sources = none ↔
      ¬ ∀ site, HeadCompatible innerAnnotation prescribed
        (extendAt outerAnnotation outerProducer snapshot site) (sources site) := by
  rw [← checkSources_iff]
  unfold certify
  split
  next accepted =>
    constructor
    · intro impossible
      cases impossible
    · intro denied
      exact False.elim (denied accepted)
  next rejected => exact ⟨fun _ => rejected, fun _ => rfl⟩

end Inner

end Minerva.Affect.DependentCode.Nested.Compatibility

/-- info: 'Minerva.Affect.DependentCode.Nested.Compatibility.one_call_support_iff_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Compatibility.one_call_support_iff_packets

/-- info: 'Minerva.Affect.DependentCode.Nested.Compatibility.checkHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Compatibility.checkHead

/-- info: 'Minerva.Affect.DependentCode.Nested.Compatibility.checkHead_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Compatibility.checkHead_iff

/-- info: 'Minerva.Affect.DependentCode.Nested.Compatibility.checkSources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Compatibility.checkSources

/-- info: 'Minerva.Affect.DependentCode.Nested.Compatibility.checkSources_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Compatibility.checkSources_iff

/-- info: 'Minerva.Affect.DependentCode.Nested.Compatibility.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Compatibility.certify

/-- info: 'Minerva.Affect.DependentCode.Nested.Compatibility.certify_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Compatibility.certify_source

/-- info: 'Minerva.Affect.DependentCode.Nested.Compatibility.certify_some_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Compatibility.certify_some_iff

/-- info: 'Minerva.Affect.DependentCode.Nested.Compatibility.certify_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Compatibility.certify_existing

/-- info: 'Minerva.Affect.DependentCode.Nested.Compatibility.certify_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Compatibility.certify_none_iff
