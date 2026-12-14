import Mathlib.Data.List.Sort

/- Ordered observations of the existing list-backed BTreeMap carrier. These
are primitive map observations, not a second causal-merge implementation. -/
namespace Minerva.Verification.DotFunCausalMergeEntries

variable {K V : Type} [LinearOrder K]

def Ordered (entries : List (K × V)) : Prop :=
  entries.Pairwise (fun a b => a.1 < b.1)

def read (query : K) : List (K × V) → Option V
  | [] => none
  | (key, value) :: rest =>
      if query < key then none else if query = key then some value else read query rest

def write (key : K) (value : V) : List (K × V) → List (K × V)
  | [] => [(key, value)]
  | held@(heldKey, _) :: rest =>
      if key < heldKey then (key, value) :: held :: rest
      else if key = heldKey then (key, value) :: rest
      else held :: write key value rest

theorem read_mem {query : K} {value : V} {entries : List (K × V)}
    (found : read query entries = some value) : (query, value) ∈ entries := by
  induction entries with
  | nil => simp [read] at found
  | cons entry rest ih =>
      rcases entry with ⟨key, held⟩
      by_cases below : query < key
      · simp [read, below] at found
      · by_cases same : query = key
        · subst key
          simp [read] at found
          cases found
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (by simpa [read, below, same] using found))

theorem mem_read {query : K} {value : V} {entries : List (K × V)}
    (ordered : Ordered entries) (member : (query, value) ∈ entries) :
    read query entries = some value := by
  induction entries with
  | nil => simp at member
  | cons entry rest ih =>
      rcases entry with ⟨key, held⟩
      rcases List.pairwise_cons.mp ordered with ⟨before, tail⟩
      rcases List.mem_cons.mp member with same | later
      · cases same
        simp [read]
      · have above : key < query := before _ later
        simp [read, not_lt_of_gt above, ne_of_gt above, ih tail later]

theorem read_some_iff {query : K} {value : V} {entries : List (K × V)}
    (ordered : Ordered entries) : read query entries = some value ↔ (query, value) ∈ entries :=
  ⟨read_mem, mem_read ordered⟩

private instance : Std.Antisymm (fun a b : K × V => a.1 < b.1) where
  antisymm _ _ forward backward := False.elim (lt_asymm forward backward)

private instance : Std.Irrefl (fun a b : K × V => a.1 < b.1) where
  irrefl _ := lt_irrefl _

theorem ext {left right : List (K × V)} (hl : Ordered left) (hr : Ordered right)
    (same : ∀ query, read query left = read query right) : left = right := by
  apply List.Pairwise.eq_of_mem_iff hl hr
  intro ⟨key, value⟩
  rw [← read_some_iff hl, ← read_some_iff hr, same]

theorem read_write (query key : K) (value : V) (entries : List (K × V)) :
    read query (write key value entries) =
      if query = key then some value else read query entries := by
  induction entries with
  | nil =>
      by_cases same : query = key <;> simp [read, write, same]
  | cons entry rest ih =>
      rcases entry with ⟨heldKey, held⟩
      by_cases same : query = key
      · subst query
        by_cases below : key < heldKey
        · simp [write, below, read]
        · by_cases equal : key = heldKey
          · subst heldKey; simp [write, read]
          · simp [write, below, equal, read, ih]
      · by_cases below : key < heldKey
        · by_cases queryBelow : query < key
          · have oldBelow : query < heldKey := lt_trans queryBelow below
            simp [write, below, read, queryBelow, oldBelow, same]
          · simp [write, below, read, queryBelow, same]
        · by_cases equal : key = heldKey
          · subst heldKey; simp [write, read, same]
          · simp [write, below, equal, read, ih, same]

theorem write_read (query : K) (value : V) (entries : List (K × V))
    (found : read query entries = some value) : write query value entries = entries := by
  induction entries with
  | nil => simp [read] at found
  | cons head rest ih =>
      rcases head with ⟨key, held⟩
      by_cases below : query < key
      · simp [read, below] at found
      · by_cases same : query = key
        · subst key
          simp [read] at found
          cases found
          simp [write]
        · simp only [read, if_neg below, if_neg same] at found
          simp [write, below, same, ih found]

theorem write_above (query : K) (value : V) (entries : List (K × V))
    (above : ∀ entry ∈ entries, entry.1 < query) :
    write query value entries = entries ++ [(query, value)] := by
  induction entries with
  | nil => rfl
  | cons head rest ih =>
      have headBelow := above head List.mem_cons_self
      simp [write, not_lt_of_gt headBelow, ne_of_gt headBelow,
        ih (fun entry member => above entry (List.mem_cons_of_mem _ member))]

theorem write_keys (key : K) (value : V) (entries : List (K × V))
    (entry : K × V) (member : entry ∈ write key value entries) :
    entry.1 = key ∨ ∃ old ∈ entries, old.1 = entry.1 := by
  induction entries with
  | nil =>
      simp [write] at member
      subst entry
      exact Or.inl rfl
  | cons head rest ih =>
      by_cases below : key < head.1
      · simp only [write, if_pos below, List.mem_cons] at member
        rcases member with rfl | rfl | later
        · exact Or.inl rfl
        · exact Or.inr ⟨head, List.mem_cons_self, rfl⟩
        · exact Or.inr ⟨entry, List.mem_cons_of_mem _ later, rfl⟩
      · by_cases same : key = head.1
        · simp only [write, if_neg below, if_pos same, List.mem_cons] at member
          rcases member with rfl | later
          · exact Or.inl rfl
          · exact Or.inr ⟨entry, List.mem_cons_of_mem _ later, rfl⟩
        · simp only [write, if_neg below, if_neg same, List.mem_cons] at member
          rcases member with rfl | later
          · exact Or.inr ⟨head, List.mem_cons_self, rfl⟩
          · rcases ih later with inserted | ⟨old, oldMember, oldKey⟩
            · exact Or.inl inserted
            · exact Or.inr ⟨old, List.mem_cons_of_mem _ oldMember, oldKey⟩

theorem ordered_write (key : K) (value : V) {entries : List (K × V)}
    (ordered : Ordered entries) : Ordered (write key value entries) := by
  induction entries with
  | nil => simp [write, Ordered]
  | cons head rest ih =>
      rcases head with ⟨heldKey, held⟩
      rcases List.pairwise_cons.mp ordered with ⟨before, tail⟩
      by_cases below : key < heldKey
      · rw [write, if_pos below]
        apply List.pairwise_cons.mpr
        refine ⟨?_, ordered⟩
        intro entry member
        rcases List.mem_cons.mp member with rfl | later
        · exact below
        · exact lt_trans below (before _ later)
      · by_cases same : key = heldKey
        · subst heldKey
          simpa [write, Ordered] using ordered
        · have heldBefore : heldKey < key := lt_of_le_of_ne (le_of_not_gt below) (Ne.symm same)
          rw [write, if_neg below, if_neg same]
          apply List.pairwise_cons.mpr
          refine ⟨?_, ih tail⟩
          intro entry member
          rcases write_keys key value rest entry member with inserted | ⟨old, oldMember, oldKey⟩
          · simpa [inserted] using heldBefore
          · simpa [oldKey] using before old oldMember

theorem ordered_filter (keep : K → Bool) {entries : List (K × V)}
    (ordered : Ordered entries) : Ordered (entries.filter fun entry => keep entry.1) :=
  ordered.sublist (List.filter_sublist)

theorem read_filter (keep : K → Bool) {entries : List (K × V)}
    (ordered : Ordered entries) (query : K) :
    read query (entries.filter fun entry => keep entry.1) =
      if keep query then read query entries else none := by
  apply Option.ext
  intro value
  rw [read_some_iff (ordered_filter keep ordered)]
  by_cases retained : keep query = true
  · simp [retained, List.mem_filter, read_some_iff ordered]
  · simp [retained, List.mem_filter]

end Minerva.Verification.DotFunCausalMergeEntries

/-- info: 'Minerva.Verification.DotFunCausalMergeEntries.read_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeEntries.read_mem
/-- info: 'Minerva.Verification.DotFunCausalMergeEntries.mem_read' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeEntries.mem_read
/-- info: 'Minerva.Verification.DotFunCausalMergeEntries.read_some_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeEntries.read_some_iff
/-- info: 'Minerva.Verification.DotFunCausalMergeEntries.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeEntries.ext
/-- info: 'Minerva.Verification.DotFunCausalMergeEntries.read_write' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeEntries.read_write
/-- info: 'Minerva.Verification.DotFunCausalMergeEntries.write_read' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeEntries.write_read
/-- info: 'Minerva.Verification.DotFunCausalMergeEntries.write_above' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeEntries.write_above
/-- info: 'Minerva.Verification.DotFunCausalMergeEntries.write_keys' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeEntries.write_keys
/-- info: 'Minerva.Verification.DotFunCausalMergeEntries.ordered_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeEntries.ordered_write
/-- info: 'Minerva.Verification.DotFunCausalMergeEntries.ordered_filter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeEntries.ordered_filter
/-- info: 'Minerva.Verification.DotFunCausalMergeEntries.read_filter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeEntries.read_filter
