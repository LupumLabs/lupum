import DependentPayload.OccurrenceShared.Types
import Minerva.Affect.DependentCode.SharedSourceFormation

/-! Exact raw-data maps from the canonical generated shared-source carrier.
Natural indices retain their raw values; finite packet decoding checks its own
bounds and every Boolean coordinate. These maps assert no execution equation. -/

namespace Minerva.Verification.DependentPayload.OccurrenceShared.Maps

open Aeneas Aeneas.Std
open Minerva.Affect.DependentCode

def tri : dependent_occurrence_shared.shared_seed.Tri → Tri
  | .Zero => .zero
  | .One => .one
  | .Two => .two

def ordinal (raw : dependent_occurrence_shared.shared_seed.Ordinal) : SharedSource.Ordinal :=
  ⟨tri raw.descriptor, raw.child.val⟩

def seed (raw : dependent_occurrence_shared.shared_seed.Seed) : SharedSource.Seed :=
  ⟨tri raw.root, ordinal raw.ordinal⟩

def decl : dependent_occurrence_shared.Decl → SharedSource.Decl
  | .OrdinalRoot => .ordinalRoot
  | .BitsAt level => .bitsAt level.val

def term : dependent_occurrence_shared.Term → SharedSource.Term
  | .OrdinalZero => .ordinalZero
  | .OrdinalLast => .ordinalLast
  | .OrdinalField level => .ordinalField level.val
  | .BitsFill level bit => .bitsFill level.val bit
  | .BitsPattern level head rest => .bitsPattern level.val head rest

def node : dependent_occurrence_shared.Node → SharedSource.Node
  | .Empty => .empty
  | .Emit release slot => .emit release.val slot.val
  | .Choice first second => .choice first.val second.val
  | .Gate release child => .gate release.val child.val
  | .Captured entries => .captured (entries.val.map (·.val))

def capture (raw : dependent_occurrence_shared.Capture) : SharedSource.Capture :=
  ⟨raw.release.val, raw.child.val⟩

def level (raw : dependent_occurrence_shared.Level) : SharedSource.Level :=
  ⟨decl raw.declaration, raw.emissions.val.map term, raw.nodes.val.map node,
    raw.captures.val.map capture, raw.base.val⟩

def menu : dependent_occurrence_shared.Menu → SharedSource.Menu
  | .Original => .original
  | .HeadAssoc => .headAssoc
  | .SwapCapturedPair => .swapCapturedPair

def siteTag : dependent_occurrence_shared.SiteTag → SharedSource.SiteTag
  | .Left => .left
  | .Right => .right
  | .Gate => .gate
  | .Capture index => .capture index.val
  | .Emit => .emit

def siteKey (raw : dependent_occurrence_shared.SiteKey) : SharedSource.SiteKey :=
  ⟨raw.plan.val, raw.word.val.map siteTag⟩

def siteCase (raw : dependent_occurrence_shared.SiteCase) : SharedSource.SiteCase :=
  ⟨siteKey raw.key, raw.next.val⟩

def routeKind : dependent_occurrence_shared.RouteKind → SharedSource.RouteKind
  | .Closed next => .closed next.val
  | .Select prior cases otherwise =>
      .select prior.val (cases.val.map siteCase) otherwise.val

def route (raw : dependent_occurrence_shared.Route) : SharedSource.Route :=
  ⟨raw.owner_call.val, routeKind raw.kind⟩

def planKind : dependent_occurrence_shared.PlanKind → SharedSource.PlanKind
  | .Done => .done
  | .Call selected routes => .call (menu selected) (routes.val.map (·.val))

def plan (raw : dependent_occurrence_shared.Plan) : SharedSource.Plan :=
  ⟨raw.level.val, planKind raw.kind⟩

def source (raw : dependent_occurrence_shared.Source) : SharedSource.Source :=
  ⟨raw.scope.val, seed raw.seed, raw.levels.val.map level,
    raw.plans.val.map plan, raw.routes.val.map route, raw.root_plan.val⟩

def ordinalPacket (raw : dependent_occurrence_shared.shared_seed.Ordinal) :
    Option (Packet .ordinal) :=
  if valid : (ordinal raw).child < (ordinal raw).descriptor.width then
    some ((ordinal raw).packet valid)
  else none

def bitsData : dependent_occurrence_shared.shared_seed.BitsData → List Bool
  | .One first => [first]
  | .Two first second => [first, second]
  | .Three first second third => [first, second, third]
  | .Four first second third fourth => [first, second, third, fourth]

def packet : dependent_occurrence_shared.shared_seed.Packet →
    Option ((family : Family) × Packet family)
  | .Ordinal raw => (ordinalPacket raw).map fun value => ⟨.ordinal, value⟩
  | .Bits origin raw =>
      match ordinalPacket origin with
      | none => none
      | some parent =>
          let values := bitsData raw
          if same : values.length = parent.2.val + 1 then
            some ⟨.bits, ⟨parent, fun index => values.get (Fin.cast same.symm index)⟩⟩
          else none

end Minerva.Verification.DependentPayload.OccurrenceShared.Maps

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.tri' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.tri

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.ordinal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.ordinal

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.seed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.seed

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.decl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.decl

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.term' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.term

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.node' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.node

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.capture' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.capture

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.level' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.level

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.menu' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.menu

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.siteTag' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.siteTag

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.siteKey' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.siteKey

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.siteCase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.siteCase

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.routeKind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.routeKind

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.route' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.route

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.planKind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.planKind

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.plan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.plan

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.source

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.ordinalPacket' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.ordinalPacket

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.bitsData' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.bitsData

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Maps.packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Maps.packet
