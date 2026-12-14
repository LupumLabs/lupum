theory Lifecycle_Predicate imports "HOL-Library.Word" Symbolic_Wire begin

text \<open>Fixed images of the generated lifecycle types. Claims name constructors by qualified
  names only. Failed interpretation is distinct from a false claim.\<close>

datatype Slot = Free "32 word" | Active "32 word" | Retiring "32 word" | Exhausted
datatype Decision = Stale | NeedsOwner | Ready

datatype kind = BoolKind | WordKind | SlotKind | OptionKind | DecisionKind

datatype raw_value = BoolValue bool | WordValue "32 word" | SlotValue Slot
  | OptionValue "32 word option" | DecisionValue Decision

datatype raw_term = Literal bool | Constant "32 word" | Parameter nat
  | Choose raw_term raw_term raw_term
  | SlotOf nat raw_term | SlotExhausted | OptionNone | OptionSome raw_term
  | DecisionOf nat | Equal kind raw_term raw_term

datatype raw_claim = Returns raw_term | Both raw_claim raw_claim | Guard raw_term raw_claim

fun kind_of :: "raw_value \<Rightarrow> kind" where
  "kind_of (BoolValue _) = BoolKind"
| "kind_of (WordValue _) = WordKind"
| "kind_of (SlotValue _) = SlotKind"
| "kind_of (OptionValue _) = OptionKind"
| "kind_of (DecisionValue _) = DecisionKind"

definition slot_of :: "nat \<Rightarrow> 32 word \<Rightarrow> Slot option" where
  "slot_of variant payload = (if variant = 0 then Some (Free payload)
    else if variant = 1 then Some (Active payload)
    else if variant = 2 then Some (Retiring payload) else None)"

definition decision_of :: "nat \<Rightarrow> Decision option" where
  "decision_of variant = (if variant = 0 then Some Stale
    else if variant = 1 then Some NeedsOwner
    else if variant = 2 then Some Ready else None)"

fun eval_term :: "raw_value list \<Rightarrow> raw_term \<Rightarrow> raw_value option" where
  "eval_term inputs (Literal flag) = Some (BoolValue flag)"
| "eval_term inputs (Constant word) = Some (WordValue word)"
| "eval_term inputs (Parameter index) =
    (if index < length inputs then Some (inputs ! index) else None)"
| "eval_term inputs (Choose condition yes no) =
    (case eval_term inputs condition of
      Some (BoolValue guard) \<Rightarrow> (if guard then eval_term inputs yes else eval_term inputs no)
    | _ \<Rightarrow> None)"
| "eval_term inputs (SlotOf variant payload) =
    (case eval_term inputs payload of
      Some (WordValue word) \<Rightarrow> map_option SlotValue (slot_of variant word)
    | _ \<Rightarrow> None)"
| "eval_term inputs SlotExhausted = Some (SlotValue Exhausted)"
| "eval_term inputs OptionNone = Some (OptionValue None)"
| "eval_term inputs (OptionSome payload) =
    (case eval_term inputs payload of
      Some (WordValue word) \<Rightarrow> Some (OptionValue (Some word))
    | _ \<Rightarrow> None)"
| "eval_term inputs (DecisionOf variant) = map_option DecisionValue (decision_of variant)"
| "eval_term inputs (Equal expected left right) =
    (case (eval_term inputs left, eval_term inputs right) of
      (Some x, Some y) \<Rightarrow>
        (if kind_of x = expected \<and> kind_of y = expected then Some (BoolValue (x = y)) else None)
    | _ \<Rightarrow> None)"

fun eval_claim :: "raw_value list \<Rightarrow> raw_value \<Rightarrow> raw_claim \<Rightarrow> bool option" where
  "eval_claim inputs returned (Returns expected) =
    map_option (\<lambda>value. returned = value) (eval_term inputs expected)"
| "eval_claim inputs returned (Both left right) =
    (case (eval_claim inputs returned left, eval_claim inputs returned right) of
      (Some p, Some q) \<Rightarrow> Some (p \<and> q) | _ \<Rightarrow> None)"
| "eval_claim inputs returned (Guard condition claim) =
    (case (eval_term inputs condition, eval_claim inputs returned claim) of
      (Some (BoolValue flag), Some p) \<Rightarrow> Some (flag \<longrightarrow> p)
    | _ \<Rightarrow> None)"

fun kind_tree :: "kind \<Rightarrow> Symbolic_Wire.tree" where
  "kind_tree BoolKind = Symbolic_Wire.Atom 0"
| "kind_tree WordKind = Symbolic_Wire.Atom 1"
| "kind_tree SlotKind = Symbolic_Wire.Atom 2"
| "kind_tree OptionKind = Symbolic_Wire.Atom 3"
| "kind_tree DecisionKind = Symbolic_Wire.Atom 4"

fun term_tree :: "raw_term \<Rightarrow> Symbolic_Wire.tree" where
  "term_tree (Literal flag) = Symbolic_Wire.node 2 [Symbolic_Wire.Atom (if flag then 1 else 0)]"
| "term_tree (Constant word) = Symbolic_Wire.node 3 [Symbolic_Wire.Atom (unat word)]"
| "term_tree (Parameter index) = Symbolic_Wire.node 4 [Symbolic_Wire.Atom index]"
| "term_tree (Choose condition yes no) =
    Symbolic_Wire.node 5 [term_tree condition, term_tree yes, term_tree no]"
| "term_tree (SlotOf variant payload) =
    Symbolic_Wire.node 25 [Symbolic_Wire.Atom variant, term_tree payload]"
| "term_tree SlotExhausted = Symbolic_Wire.node 25 [Symbolic_Wire.Atom 3]"
| "term_tree (DecisionOf variant) = Symbolic_Wire.node 26 [Symbolic_Wire.Atom variant]"
| "term_tree OptionNone = Symbolic_Wire.node 27 [Symbolic_Wire.Atom 0]"
| "term_tree (OptionSome payload) = Symbolic_Wire.node 27 [Symbolic_Wire.Atom 1, term_tree payload]"
| "term_tree (Equal expected left right) =
    Symbolic_Wire.node 28 [kind_tree expected, term_tree left, term_tree right]"

fun claim_tree :: "raw_claim \<Rightarrow> Symbolic_Wire.tree" where
  "claim_tree (Returns expected) = Symbolic_Wire.node 20 [term_tree expected]"
| "claim_tree (Both left right) = Symbolic_Wire.node 21 [claim_tree left, claim_tree right]"
| "claim_tree (Guard condition claim) = Symbolic_Wire.node 22 [term_tree condition, claim_tree claim]"

definition contract_tree :: "kind list \<Rightarrow> raw_claim \<Rightarrow> Symbolic_Wire.tree" where
  "contract_tree inputs claim = Symbolic_Wire.node 29
    [Symbolic_Wire.Atom 1, Symbolic_Wire.list_tree (map kind_tree inputs),
     kind_tree DecisionKind, claim_tree claim]"

lemma kind_tree_inj [simp]: "kind_tree a = kind_tree b \<longleftrightarrow> a = b"
  by (cases a; cases b) simp_all

lemma term_tree_inj: "term_tree a = term_tree b \<longleftrightarrow> a = b"
  by (induction a arbitrary: b; case_tac b) (auto simp: word_unat_eq_iff)

lemma claim_tree_inj: "claim_tree a = claim_tree b \<longleftrightarrow> a = b"
  by (induction a arbitrary: b; case_tac b) (auto simp: term_tree_inj)

lemma contract_tree_inj:
  "contract_tree ia a = contract_tree ib b \<longleftrightarrow> ia = ib \<and> a = b"
proof -
  have "inj kind_tree" by (simp add: inj_def)
  then show ?thesis by (simp add: contract_tree_def claim_tree_inj)
qed

lemma contract_encode_inj:
  assumes "Symbolic_Wire.bounded (contract_tree ia a)" "Symbolic_Wire.bounded (contract_tree ib b)"
    "Symbolic_Wire.encode (contract_tree ia a) = Symbolic_Wire.encode (contract_tree ib b)"
  shows "ia = ib \<and> a = b"
  using Symbolic_Wire.encode_injective[OF assms] contract_tree_inj by simp

hide_const (open) Free Active Retiring Exhausted Stale NeedsOwner Ready
  BoolKind WordKind SlotKind OptionKind DecisionKind
  BoolValue WordValue SlotValue OptionValue DecisionValue
  Literal Constant Parameter Choose SlotOf SlotExhausted OptionNone OptionSome DecisionOf Equal
  Returns Both Guard kind_of slot_of decision_of eval_term eval_claim
  kind_tree term_tree claim_tree contract_tree
hide_type (open) kind raw_value raw_term raw_claim
end
