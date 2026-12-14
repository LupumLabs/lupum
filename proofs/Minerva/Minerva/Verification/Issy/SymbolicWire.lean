import Minerva.Verification.Issy.SymbolicRaw
import Init.Omega
import Init.Data.List.Lemmas

/-! Fixed-width atoms and prefix-free trees bind the complete symbolic contract. -/

namespace Minerva.Verification.Issy.Symbolic.Wire

inductive Tree where
  | atom : Nat → Tree
  | pair : Tree → Tree → Tree
  deriving DecidableEq

def number (n : Nat) : List Nat :=
  [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

theorem number_injective {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296)
    (same : number a = number b) : a = b := by
  simp only [number, List.cons.injEq, and_true] at same
  omega

def Tree.bounded : Tree → Prop
  | .atom n => n < 4294967296
  | .pair left right => left.bounded ∧ right.bounded

instance Tree.decidableBounded : (tree : Tree) → Decidable tree.bounded
  | .atom n => inferInstanceAs (Decidable (n < 4294967296))
  | .pair left right => @instDecidableAnd _ _ (Tree.decidableBounded left)
      (Tree.decidableBounded right)

/-- Little-endian U32 atoms; one-byte tags distinguish leaves from pairs. -/
def Tree.encode : Tree → List Nat
  | .atom n => 0 :: number n
  | .pair left right => 1 :: left.encode ++ right.encode

theorem Tree.byte_bound (tree : Tree) : ∀ byte ∈ tree.encode, byte < 256 := by
  induction tree with
  | atom n => simp [encode, number, Nat.mod_lt, Nat.zero_lt_succ]
  | pair left right ihl ihr =>
      intro byte member
      simp only [encode, List.mem_cons, List.mem_append] at member
      rcases member with (rfl | member) | member
      · decide
      · exact ihl byte member
      · exact ihr byte member

theorem Tree.prefix_unique (left : Tree) : ∀ (right : Tree) (xs ys : List Nat),
    left.bounded → right.bounded → left.encode ++ xs = right.encode ++ ys →
    left = right ∧ xs = ys := by
  induction left with
  | atom a =>
      intro right xs ys ha hb same
      cases right with
      | atom b =>
          simp only [encode, number, List.cons_append, List.nil_append, List.cons.injEq,
            true_and] at same
          have eq : a = b := by simp only [bounded] at ha hb; omega
          exact ⟨congrArg Tree.atom eq, same.2.2.2.2⟩
      | pair l r => simp [encode] at same
  | pair l r ihl ihr =>
      intro right xs ys hl hr same
      cases right with
      | atom a => simp [encode] at same
      | pair l' r' =>
          simp only [encode, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at same
          obtain ⟨rfl, tailEq⟩ := ihl l' (r.encode ++ xs) (r'.encode ++ ys) hl.1 hr.1 same
          obtain ⟨rfl, suffixEq⟩ := ihr r' xs ys hl.2 hr.2 tailEq
          exact ⟨rfl, suffixEq⟩

theorem Tree.encode_injective {a b : Tree} (ha : a.bounded) (hb : b.bounded)
    (same : a.encode = b.encode) : a = b :=
  (a.prefix_unique b [] [] ha hb (by simpa using same)).1

def list : List Tree → Tree
  | [] => .atom 0
  | value :: rest => .pair value (list rest)

def node (tag : Nat) (fields : List Tree) : Tree := .pair (.atom tag) (list fields)

theorem list_inj {a b : List Tree} : list a = list b ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [list]
  | cons x xs ih => cases b <;> simp [list, ih]

theorem node_inj {a b : Nat} {xs ys : List Tree} :
    node a xs = node b ys ↔ a = b ∧ xs = ys := by
  simp [node, list_inj]

def sort : Raw.ScalarType → Tree
  | .bool => .atom 0
  | .word => .atom 1

/-- Comparison codes follow the declaration order of `Raw.Comparison`. -/
def comparison : Raw.Comparison → Nat
  | .eq => 0
  | .ne => 1
  | .lt => 2
  | .le => 3
  | .gt => 4
  | .ge => 5

def value {Word : Type} (word : Word → Nat) : Raw.Value Word → Tree
  | .literal b => node 2 [.atom (if b then 1 else 0)]
  | .constant w => node 3 [.atom (word w)]
  | .parameter n => node 4 [.atom n]
  | .branch c a b => node 5 [value word c, value word a, value word b]
  | .not v => node 32 [value word v]
  | .compare c a b => node 33 [.atom (comparison c), value word a, value word b]

def returned {Word : Type} (word : Word → Nat) : Raw.Returned Word → Tree
  | .success v => node 6 [value word v]
  | .refusal v => node 7 [value word v]
  | .branch c a b => node 8 [value word c, returned word a, returned word b]

def observation {Word : Type} (word : Word → Nat) : Raw.Observation Word → Tree
  | .pair result after => node 9 [returned word result, value word after]
  | .branch c a b => node 10 [value word c, observation word a, observation word b]

def program {Word α : Type} (word : Word → Nat) (finish : α → Tree) : Raw.Program Word α → Tree
  | .done result => node 11 [finish result]
  | .branch c a b => node 12 [value word c, program word finish a, program word finish b]
  | .call identity args next =>
      node 13 [.atom identity, list (args.map (value word)), program word finish next]
  | .callCell identity args yes no =>
      node 14 [.atom identity, list (args.map (value word)), program word finish yes, program word finish no]

def body {Word : Type} (word : Word → Nat) : Raw.Body Word → Tree
  | .scalar ty code => node 15 [sort ty, program word (value word) code]
  | .cell ty code => node 16 [sort ty, program word (observation word) code]

def definition {Word : Type} (word : Word → Nat) (entry : Raw.Definition Word) : Tree :=
  node 17 [.atom entry.identity, list (entry.parameters.map sort), body word entry.body]

/-! Schema two adds value tags 32 and 33. A contract without them keeps schema one and its bytes. -/

def widenedValue {Word : Type} : Raw.Value Word → Bool
  | .literal _ | .constant _ | .parameter _ => false
  | .branch c a b => widenedValue c || widenedValue a || widenedValue b
  | .not _ | .compare _ _ _ => true

def widenedReturned {Word : Type} : Raw.Returned Word → Bool
  | .success v | .refusal v => widenedValue v
  | .branch c a b => widenedValue c || widenedReturned a || widenedReturned b

def widenedObservation {Word : Type} : Raw.Observation Word → Bool
  | .pair result after => widenedReturned result || widenedValue after
  | .branch c a b => widenedValue c || widenedObservation a || widenedObservation b

def widenedProgram {Word α : Type} (finish : α → Bool) : Raw.Program Word α → Bool
  | .done result => finish result
  | .branch c a b => widenedValue c || widenedProgram finish a || widenedProgram finish b
  | .call _ args next => args.any widenedValue || widenedProgram finish next
  | .callCell _ args yes no =>
      args.any widenedValue || widenedProgram finish yes || widenedProgram finish no

def widenedBody {Word : Type} : Raw.Body Word → Bool
  | .scalar _ code => widenedProgram widenedValue code
  | .cell _ code => widenedProgram widenedObservation code

def schema {Word : Type} (entries : List (Raw.Definition Word)) : Nat :=
  if entries.any (fun entry => widenedBody entry.body) then 2 else 1

/-- Schema, primitive model, selected root, then newest-first definitions. -/
def module {Word : Type} (word : Word → Nat) (root : Nat) (entries : List (Raw.Definition Word)) : Tree :=
  node 18 [.atom (schema entries), .atom 1, .atom root, list (entries.map (definition word))]

theorem value_inj {Word : Type} (word : Word → Nat) (injective : ∀ a b, word a = word b → a = b)
    {a b : Raw.Value Word} : value word a = value word b ↔ a = b := by
  induction a generalizing b with
  | literal a => cases b with
    | literal b => cases a <;> cases b <;> simp [value, node_inj]
    | _ => simp [value, node_inj]
  | constant a => cases b <;> simp [value, node_inj]; exact ⟨injective a _, congrArg word⟩
  | parameter a => cases b <;> simp [value, node_inj]
  | branch c left right ihc iha ihb => cases b <;> simp [value, node_inj, ihc, iha, ihb]
  | not a ih => cases b <;> simp [value, node_inj, ih]
  | compare c left right ihl ihr =>
      cases b with
      | compare d _ _ => cases c <;> cases d <;> simp [value, node_inj, comparison, ihl, ihr]
      | _ => simp [value, node_inj]

theorem returned_inj {Word : Type} (word : Word → Nat) (injective : ∀ a b, word a = word b → a = b)
    {a b : Raw.Returned Word} : returned word a = returned word b ↔ a = b := by
  induction a generalizing b with
  | success a => cases b <;> simp [returned, node_inj, value_inj word injective]
  | refusal a => cases b <;> simp [returned, node_inj, value_inj word injective]
  | branch c left right ihl ihr => cases b <;> simp [returned, node_inj, value_inj word injective, ihl, ihr]

theorem observation_inj {Word : Type} (word : Word → Nat) (injective : ∀ a b, word a = word b → a = b)
    {a b : Raw.Observation Word} : observation word a = observation word b ↔ a = b := by
  induction a generalizing b with
  | pair result after => cases b <;> simp [observation, node_inj, returned_inj word injective, value_inj word injective]
  | branch c left right ihl ihr => cases b <;> simp [observation, node_inj, value_inj word injective, ihl, ihr]

theorem program_inj {Word α : Type} (word : Word → Nat) (finish : α → Tree)
    (word_inj : ∀ a b, word a = word b → a = b)
    (finish_inj : ∀ a b, finish a = finish b → a = b)
    {a b : Raw.Program Word α} : program word finish a = program word finish b ↔ a = b := by
  have argument_inj : ∀ a b : Raw.Value Word, value word a = value word b → a = b :=
    fun _ _ => (value_inj word word_inj).mp
  have finish_iff : ∀ a b, finish a = finish b ↔ a = b :=
    fun a b => ⟨finish_inj a b, congrArg finish⟩
  induction a generalizing b with
  | done result => cases b <;> simp [program, node_inj, finish_iff]
  | branch c left right ihl ihr => cases b <;> simp [program, node_inj, value_inj word word_inj, ihl, ihr]
  | call identity args next ih =>
      cases b <;> simp [program, node_inj, list_inj, List.map_inj_right argument_inj, ih]
  | callCell identity args yes no ihy ihn =>
      cases b <;> simp [program, node_inj, list_inj, List.map_inj_right argument_inj, ihy, ihn]

theorem sort_inj {a b : Raw.ScalarType} : sort a = sort b ↔ a = b := by
  cases a <;> cases b <;> simp [sort]

theorem body_inj {Word : Type} (word : Word → Nat) (injective : ∀ a b, word a = word b → a = b)
    {a b : Raw.Body Word} : body word a = body word b ↔ a = b := by
  have vi : ∀ a b, value word a = value word b → a = b := fun _ _ => (value_inj word injective).mp
  have oi : ∀ a b, observation word a = observation word b → a = b := fun _ _ => (observation_inj word injective).mp
  cases a <;> cases b <;> simp [body, node_inj, sort_inj, program_inj word (value word) injective vi,
    program_inj word (observation word) injective oi]

theorem definition_inj {Word : Type} (word : Word → Nat) (injective : ∀ a b, word a = word b → a = b)
    {a b : Raw.Definition Word} : definition word a = definition word b ↔ a = b := by
  have si : ∀ a b, sort a = sort b → a = b := fun _ _ => sort_inj.mp
  cases a; cases b
  simp [definition, node_inj, list_inj, List.map_inj_right si, body_inj word injective]

theorem module_inj {Word : Type} (word : Word → Nat) (injective : ∀ a b, word a = word b → a = b)
    {ra rb : Nat} {a b : List (Raw.Definition Word)} :
    module word ra a = module word rb b ↔ ra = rb ∧ a = b := by
  have di : ∀ a b, definition word a = definition word b → a = b := fun _ _ => (definition_inj word injective).mp
  -- The schema atom is a function of the definitions, so it adds no equation.
  constructor
  · intro same
    simp only [module, node_inj, list_inj, List.cons.injEq, Tree.atom.injEq, List.map_inj_right di] at same
    exact ⟨same.2.2.2.1, same.2.2.2.2.1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem module_encode_inj {Word : Type} (word : Word → Nat)
    (injective : ∀ a b, word a = word b → a = b)
    {ra rb : Nat} {a b : List (Raw.Definition Word)}
    (ha : (module word ra a).bounded) (hb : (module word rb b).bounded)
    (same : (module word ra a).encode = (module word rb b).encode) : ra = rb ∧ a = b :=
  (module_inj word injective).mp (Tree.encode_injective ha hb same)

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.number_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.number_injective
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.Tree.byte_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.Tree.byte_bound
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.Tree.prefix_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.Tree.prefix_unique
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.Tree.encode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.Tree.encode_injective
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.list_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.list_inj
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.node_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.node_inj
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.value_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.value_inj
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.returned_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.returned_inj
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.observation_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.observation_inj
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.program_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.program_inj
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.sort_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.sort_inj
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.body_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.body_inj
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.definition_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.definition_inj
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.module_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.module_inj
/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.module_encode_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.module_encode_inj

end Minerva.Verification.Issy.Symbolic.Wire
