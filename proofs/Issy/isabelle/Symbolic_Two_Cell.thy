theory Symbolic_Two_Cell imports Symbolic_Predicate begin

text \<open>Two mutable cells of one root function: the Rust result, then the final values of
  both cells in source order. Tag 30 encodes an observation and tag 31 a claim about one
  final cell by position. Tag 32 opens a two-cell claim contract; its first atom is the
  version. Tags 9 and 19 keep their one-cell meaning. Failed interpretation is distinct
  from a false claim.\<close>

type_synonym 'w cells =
  "('w Symbolic_Semantics.scalar + 'w Symbolic_Semantics.scalar) \<times>
    'w Symbolic_Semantics.scalar \<times> 'w Symbolic_Semantics.scalar"

datatype 'w observation2 =
    Triple "'w Symbolic_Semantics.returned" "'w Symbolic_Semantics.expression"
      "'w Symbolic_Semantics.expression"
  | Branch2 "'w Symbolic_Semantics.expression" "'w observation2" "'w observation2"

fun eval_observation2 :: "'w::linorder Symbolic_Semantics.scalar list \<Rightarrow> 'w observation2 \<Rightarrow> 'w cells option" where
  "eval_observation2 inputs (Triple returned first second) =
    (case (Symbolic_Semantics.eval_returned inputs returned, Symbolic_Semantics.eval_value inputs first,
        Symbolic_Semantics.eval_value inputs second) of
      (Some result, Some one, Some two) \<Rightarrow> Some (result, one, two)
    | _ \<Rightarrow> None)"
| "eval_observation2 inputs (Branch2 condition yes no) =
    (case Symbolic_Semantics.eval_value inputs condition of
      Some (Symbolic_Semantics.Boolean guard) \<Rightarrow> eval_observation2 inputs (if guard then yes else no)
    | _ \<Rightarrow> None)"

definition embed_cells :: "('a \<Rightarrow> 'w Symbolic_Semantics.scalar) \<Rightarrow> ('a + 'a) \<times> 'a \<times> 'a \<Rightarrow> 'w cells" where
  "embed_cells inject_scalar result =
    (map_sum inject_scalar inject_scalar (fst result), inject_scalar (fst (snd result)),
      inject_scalar (snd (snd result)))"

text \<open>The root of a two-cell contract. No callee observes two cells.\<close>

datatype 'w root2 = Root2 "Symbolic_Wire.scalar_type list" Symbolic_Wire.scalar_type
  "('w, 'w observation2) Symbolic_Semantics.program"

fun observation2_tree :: "('w \<Rightarrow> nat) \<Rightarrow> 'w observation2 \<Rightarrow> Symbolic_Wire.tree" where
  "observation2_tree word (Triple result first second) = Symbolic_Wire.node 30
    [Symbolic_Wire.returned_tree word result, Symbolic_Wire.value_tree word first,
     Symbolic_Wire.value_tree word second]"
| "observation2_tree word (Branch2 c a b) = Symbolic_Wire.node 10
    [Symbolic_Wire.value_tree word c, observation2_tree word a, observation2_tree word b]"

fun root2_tree :: "('w \<Rightarrow> nat) \<Rightarrow> 'w root2 \<Rightarrow> Symbolic_Wire.tree" where
  "root2_tree word (Root2 params payload code) = Symbolic_Wire.node 17
    [Symbolic_Wire.Atom 0, Symbolic_Wire.list_tree (map Symbolic_Wire.sort_tree params),
     Symbolic_Wire.node 16 [Symbolic_Wire.sort_tree payload,
       Symbolic_Wire.program_tree word (observation2_tree word) code]]"

text \<open>The one-cell module layout with the two-cell root first, then newest-first helpers.\<close>

fun widened_observation2 :: "'w observation2 \<Rightarrow> bool" where
  "widened_observation2 (Triple result first second) =
    (Symbolic_Wire.widened_returned result \<or> Symbolic_Wire.widened_value first \<or>
      Symbolic_Wire.widened_value second)"
| "widened_observation2 (Branch2 condition yes no) =
    (Symbolic_Wire.widened_value condition \<or> widened_observation2 yes \<or> widened_observation2 no)"

fun widened_root2 :: "'w root2 \<Rightarrow> bool" where
  "widened_root2 (Root2 _ _ code) = Symbolic_Wire.widened_program widened_observation2 code"

definition wire_schema2 :: "'w root2 \<Rightarrow> 'w Symbolic_Wire.entry list \<Rightarrow> nat" where
  "wire_schema2 root helpers =
    (if widened_root2 root \<or> list_ex Symbolic_Wire.widened_entry helpers then 2 else 1)"

definition module2_tree :: "('w \<Rightarrow> nat) \<Rightarrow> 'w root2 \<Rightarrow> 'w Symbolic_Wire.entry list \<Rightarrow> Symbolic_Wire.tree" where
  "module2_tree word root helpers = Symbolic_Wire.node 18
    [Symbolic_Wire.Atom (wire_schema2 root helpers), Symbolic_Wire.Atom 1, Symbolic_Wire.Atom 0,
     Symbolic_Wire.list_tree (root2_tree word root # map (Symbolic_Wire.definition_tree word) helpers)]"

datatype 'w postcondition2 = After2 nat "'w Symbolic_Semantics.expression"
  | ReturnedEquals2 "'w Symbolic_Semantics.returned"
  | Both2 "'w postcondition2" "'w postcondition2"
  | Guard2 "'w Symbolic_Semantics.expression" "'w postcondition2"
  | Alternative2 bool "'w postcondition2"

text \<open>Positions other than 0 and 1 have no final value.\<close>

definition final_cell :: "'w cells \<Rightarrow> nat \<Rightarrow> 'w Symbolic_Semantics.scalar option" where
  "final_cell outcome index =
    (if index = 0 then Some (fst (snd outcome)) else if index = 1 then Some (snd (snd outcome)) else None)"

fun eval_predicate2 :: "'w::linorder Symbolic_Semantics.scalar list \<Rightarrow> 'w cells \<Rightarrow> 'w postcondition2 \<Rightarrow> bool option" where
  "eval_predicate2 inputs outcome (After2 index value) =
    (case (final_cell outcome index, Symbolic_Semantics.eval_value inputs value) of
      (Some final, Some expected) \<Rightarrow> Some (final = expected)
    | _ \<Rightarrow> None)"
| "eval_predicate2 inputs outcome (ReturnedEquals2 value) =
    map_option (\<lambda>expected. fst outcome = expected) (Symbolic_Semantics.eval_returned inputs value)"
| "eval_predicate2 inputs outcome (Both2 left right) =
    (case (eval_predicate2 inputs outcome left, eval_predicate2 inputs outcome right) of
      (Some p, Some q) \<Rightarrow> Some (p \<and> q) | _ \<Rightarrow> None)"
| "eval_predicate2 inputs outcome (Guard2 condition claim) =
    (case (Symbolic_Semantics.eval_value inputs condition, eval_predicate2 inputs outcome claim) of
      (Some (Symbolic_Semantics.Boolean flag), Some p) \<Rightarrow> Some (flag \<longrightarrow> p)
    | _ \<Rightarrow> None)"
| "eval_predicate2 inputs outcome (Alternative2 flag claim) =
    map_option (\<lambda>p. isl (fst outcome) = flag \<longrightarrow> p) (eval_predicate2 inputs outcome claim)"

fun predicate2_tree :: "('w \<Rightarrow> nat) \<Rightarrow> 'w postcondition2 \<Rightarrow> Symbolic_Wire.tree" where
  "predicate2_tree word (After2 index value) =
    Symbolic_Wire.node 31 [Symbolic_Wire.Atom index, Symbolic_Wire.value_tree word value]"
| "predicate2_tree word (ReturnedEquals2 value) =
    Symbolic_Wire.node 20 [Symbolic_Wire.returned_tree word value]"
| "predicate2_tree word (Both2 left right) =
    Symbolic_Wire.node 21 [predicate2_tree word left, predicate2_tree word right]"
| "predicate2_tree word (Guard2 condition claim) =
    Symbolic_Wire.node 22 [Symbolic_Wire.value_tree word condition, predicate2_tree word claim]"
| "predicate2_tree word (Alternative2 flag claim) =
    Symbolic_Wire.node 24 [Symbolic_Wire.Atom (if flag then 1 else 0), predicate2_tree word claim]"

fun widened_predicate2 :: "'w postcondition2 \<Rightarrow> bool" where
  "widened_predicate2 (After2 _ value) = Symbolic_Wire.widened_value value"
| "widened_predicate2 (ReturnedEquals2 value) = Symbolic_Wire.widened_returned value"
| "widened_predicate2 (Both2 left right) = (widened_predicate2 left \<or> widened_predicate2 right)"
| "widened_predicate2 (Guard2 condition claim) =
    (Symbolic_Wire.widened_value condition \<or> widened_predicate2 claim)"
| "widened_predicate2 (Alternative2 _ claim) = widened_predicate2 claim"

definition predicate2_contract_tree :: "('w \<Rightarrow> nat) \<Rightarrow> Symbolic_Wire.scalar_type list \<Rightarrow>
    Symbolic_Wire.scalar_type \<Rightarrow> 'w postcondition2 \<Rightarrow> Symbolic_Wire.tree" where
  "predicate2_contract_tree word inputs payload claim = Symbolic_Wire.node 32
    [Symbolic_Wire.Atom (if widened_predicate2 claim then 2 else 1), Symbolic_Wire.list_tree (map Symbolic_Wire.sort_tree inputs),
     Symbolic_Wire.sort_tree payload, predicate2_tree word claim]"

lemma observation2_tree_inj:
  "inj word \<Longrightarrow> observation2_tree word a = observation2_tree word b \<longleftrightarrow> a = b"
  by (induction a arbitrary: b; case_tac b)
    (auto simp: Symbolic_Wire.value_tree_inj Symbolic_Wire.returned_tree_inj)

lemma observation2_tree_ne_observation_tree:
  "observation2_tree word a \<noteq> Symbolic_Wire.observation_tree word' b"
  by (induction a arbitrary: b; case_tac b) auto

lemma root2_tree_inj:
  assumes "inj word"
  shows "root2_tree word a = root2_tree word b \<longleftrightarrow> a = b"
proof -
  have si: "inj Symbolic_Wire.sort_tree" by (simp add: inj_def)
  have oi: "inj (observation2_tree word)" using assms by (auto simp: inj_def observation2_tree_inj)
  show ?thesis using assms
    by (cases a; cases b) (simp add: si oi Symbolic_Wire.program_tree_inj)
qed

lemma module2_tree_inj:
  assumes "inj word"
  shows "module2_tree word ra a = module2_tree word rb b \<longleftrightarrow> ra = rb \<and> a = b"
proof -
  have "inj (Symbolic_Wire.definition_tree word)"
    using assms by (auto simp: inj_def Symbolic_Wire.definition_tree_inj)
  then show ?thesis using assms by (auto simp: module2_tree_def root2_tree_inj)
qed

lemma module2_encode_inj:
  assumes "inj word" "Symbolic_Wire.bounded (module2_tree word ra a)"
    "Symbolic_Wire.bounded (module2_tree word rb b)"
    "Symbolic_Wire.encode (module2_tree word ra a) = Symbolic_Wire.encode (module2_tree word rb b)"
  shows "ra = rb \<and> a = b"
  using Symbolic_Wire.encode_injective[OF assms(2-4)] module2_tree_inj[OF assms(1)] by simp

lemma predicate2_tree_inj:
  "inj word \<Longrightarrow> predicate2_tree word a = predicate2_tree word b \<longleftrightarrow> a = b"
  by (induction a arbitrary: b; case_tac b)
    (auto simp: Symbolic_Wire.value_tree_inj Symbolic_Wire.returned_tree_inj)

lemma predicate2_contract_tree_inj:
  assumes "inj word"
  shows "predicate2_contract_tree word ia pa a = predicate2_contract_tree word ib pb b
    \<longleftrightarrow> ia = ib \<and> pa = pb \<and> a = b"
proof -
  have si: "inj Symbolic_Wire.sort_tree" by (simp add: inj_def)
  show ?thesis by (auto simp: predicate2_contract_tree_def si predicate2_tree_inj[OF assms])
qed

lemma predicate2_contract_encode_inj:
  assumes "inj word" "Symbolic_Wire.bounded (predicate2_contract_tree word ia pa a)"
    "Symbolic_Wire.bounded (predicate2_contract_tree word ib pb b)"
    "Symbolic_Wire.encode (predicate2_contract_tree word ia pa a) =
      Symbolic_Wire.encode (predicate2_contract_tree word ib pb b)"
  shows "ia = ib \<and> pa = pb \<and> a = b"
  using Symbolic_Wire.encode_injective[OF assms(2-4)] predicate2_contract_tree_inj[OF assms(1)] by simp

lemma predicate2_contract_ne_predicate_contract:
  "predicate2_contract_tree word ia pa a \<noteq> Symbolic_Predicate.predicate_contract_tree word' ib pb b"
  by (simp add: predicate2_contract_tree_def Symbolic_Predicate.predicate_contract_tree_def)

hide_type (open) cells observation2 root2 postcondition2
hide_const (open) Triple Branch2 eval_observation2 embed_cells Root2 observation2_tree root2_tree
  widened_observation2 widened_root2 wire_schema2 module2_tree After2 ReturnedEquals2 Both2 Guard2 Alternative2 final_cell eval_predicate2
  predicate2_tree widened_predicate2 predicate2_contract_tree
end
