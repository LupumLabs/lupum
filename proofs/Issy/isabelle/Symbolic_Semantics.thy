theory Symbolic_Semantics imports Main begin

text \<open>Words remain abstract: this fragment copies and compares values without
  arithmetic. Comparisons use the word type's linear order.
  Failed interpretation is distinct from an observed Rust refusal.\<close>

lemma choose_not: "(if condition then False else True) = (\<not> condition)"
  by (cases condition) simp_all

lemma choose_conj: "(if condition then other else False) = (condition \<and> other)"
  by (cases condition) simp_all

datatype comparison = Equal | Unequal | Less | LessEqual | Greater | GreaterEqual

fun eval_comparison :: "comparison \<Rightarrow> 'w::linorder \<Rightarrow> 'w \<Rightarrow> bool" where
  "eval_comparison Equal left right = (left = right)"
| "eval_comparison Unequal left right = (left \<noteq> right)"
| "eval_comparison Less left right = (left < right)"
| "eval_comparison LessEqual left right = (left \<le> right)"
| "eval_comparison Greater left right = (left > right)"
| "eval_comparison GreaterEqual left right = (left \<ge> right)"

datatype 'w scalar = Boolean bool | Word 'w
datatype 'w expression = Literal bool | Constant 'w | Parameter nat
  | Choose "'w expression" "'w expression" "'w expression"
  | Negation "'w expression" | Compare comparison "'w expression" "'w expression"
datatype 'w returned = Success "'w expression" | Refusal "'w expression"
  | ResultBranch "'w expression" "'w returned" "'w returned"
datatype 'w observation = Pair "'w returned" "'w expression"
  | Branch "'w expression" "'w observation" "'w observation"
datatype ('w, 'a) program = Done 'a
  | ProgramBranch "'w expression" "('w, 'a) program" "('w, 'a) program"
  | Call nat "'w expression list" "('w, 'a) program"
  | CallCell nat "'w expression list" "('w, 'a) program" "('w, 'a) program"
datatype 'w outcome = Scalar "'w scalar"
  | Cell "('w scalar + 'w scalar) \<times> 'w scalar"

type_synonym 'w helpers = "nat \<Rightarrow> 'w scalar list \<Rightarrow> 'w outcome option"

fun eval_value :: "'w::linorder scalar list \<Rightarrow> 'w expression \<Rightarrow> 'w scalar option" where
  "eval_value inputs (Literal value) = Some (Boolean value)"
| "eval_value inputs (Constant value) = Some (Word value)"
| "eval_value inputs (Parameter index) =
    (if index < length inputs then Some (inputs ! index) else None)"
| "eval_value inputs (Choose condition yes no) =
    (case eval_value inputs condition of
      Some (Boolean guard) \<Rightarrow> eval_value inputs (if guard then yes else no)
    | _ \<Rightarrow> None)"
| "eval_value inputs (Negation value) =
    (case eval_value inputs value of
      Some (Boolean guard) \<Rightarrow> Some (Boolean (\<not> guard))
    | _ \<Rightarrow> None)"
| "eval_value inputs (Compare comparison left right) =
    (case (eval_value inputs left, eval_value inputs right) of
      (Some (Word first), Some (Word second)) \<Rightarrow>
        Some (Boolean (eval_comparison comparison first second))
    | _ \<Rightarrow> None)"

fun eval_returned ::
  "'w::linorder scalar list \<Rightarrow> 'w returned \<Rightarrow> ('w scalar + 'w scalar) option" where
  "eval_returned inputs (Success value) = map_option Inl (eval_value inputs value)"
| "eval_returned inputs (Refusal value) = map_option Inr (eval_value inputs value)"
| "eval_returned inputs (ResultBranch condition yes no) =
    (case eval_value inputs condition of
      Some (Boolean guard) \<Rightarrow> eval_returned inputs (if guard then yes else no)
    | _ \<Rightarrow> None)"

fun eval_observation ::
  "'w::linorder scalar list \<Rightarrow> 'w observation \<Rightarrow>
    (('w scalar + 'w scalar) \<times> 'w scalar) option" where
  "eval_observation inputs (Pair returned after) =
    (case (eval_returned inputs returned, eval_value inputs after) of
      (Some result, Some final) \<Rightarrow> Some (result, final)
    | _ \<Rightarrow> None)"
| "eval_observation inputs (Branch condition yes no) =
    (case eval_value inputs condition of
      Some (Boolean guard) \<Rightarrow> eval_observation inputs (if guard then yes else no)
    | _ \<Rightarrow> None)"

fun eval_arguments :: "'w::linorder scalar list \<Rightarrow> 'w expression list \<Rightarrow> 'w scalar list option" where
  "eval_arguments inputs [] = Some []"
| "eval_arguments inputs (value # rest) =
    (case (eval_value inputs value, eval_arguments inputs rest) of
      (Some head, Some tail) \<Rightarrow> Some (head # tail)
    | _ \<Rightarrow> None)"

fun eval_program ::
  "('w scalar list \<Rightarrow> 'a \<Rightarrow> 'b option) \<Rightarrow>
    'w::linorder helpers \<Rightarrow> 'w scalar list \<Rightarrow> ('w, 'a) program \<Rightarrow> 'b option" where
  "eval_program interpret helpers inputs (Done value) = interpret inputs value"
| "eval_program interpret helpers inputs (ProgramBranch condition yes no) =
    (case eval_value inputs condition of
      Some (Boolean guard) \<Rightarrow> eval_program interpret helpers inputs (if guard then yes else no)
    | _ \<Rightarrow> None)"
| "eval_program interpret helpers inputs (Call identity arguments next) =
    (case eval_arguments inputs arguments of
      Some values \<Rightarrow> (case helpers identity values of
        Some (Scalar value) \<Rightarrow> eval_program interpret helpers (value # inputs) next
      | _ \<Rightarrow> None)
    | None \<Rightarrow> None)"
| "eval_program interpret helpers inputs (CallCell identity arguments yes no) =
    (case eval_arguments inputs arguments of
      Some values \<Rightarrow> (case helpers identity values of
        Some (Cell (Inl payload, after)) \<Rightarrow>
          eval_program interpret helpers (payload # after # inputs) yes
      | Some (Cell (Inr payload, after)) \<Rightarrow>
          eval_program interpret helpers (payload # after # inputs) no
      | _ \<Rightarrow> None)
    | None \<Rightarrow> None)"

definition embed_cell :: "('a \<Rightarrow> 'w scalar) \<Rightarrow> ('a + 'a) \<times> 'a \<Rightarrow>
  ('w scalar + 'w scalar) \<times> 'w scalar" where
  "embed_cell inject_scalar result =
    (map_sum inject_scalar inject_scalar (fst result), inject_scalar (snd result))"

hide_type (open) comparison scalar expression returned observation program outcome helpers
hide_const (open) Equal Unequal Less LessEqual Greater GreaterEqual eval_comparison
  Boolean Word Literal Constant Parameter Choose Negation Compare Success Refusal
  ResultBranch Pair Branch Done ProgramBranch Call CallCell Scalar Cell
  eval_value eval_returned eval_observation eval_arguments eval_program embed_cell

end
