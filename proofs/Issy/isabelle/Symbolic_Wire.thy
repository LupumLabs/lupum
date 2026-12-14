theory Symbolic_Wire imports Symbolic_Semantics begin

datatype tree = Atom nat | Pair tree tree

fun bounded :: "tree \<Rightarrow> bool" where
  "bounded (Atom n) = (n < 4294967296)"
| "bounded (Pair a b) = (bounded a \<and> bounded b)"

definition number :: "nat \<Rightarrow> nat list" where
  "number n = [n mod 256, n div 256 mod 256, n div 65536 mod 256, n div 16777216 mod 256]"

lemma number_reconstruct:
  fixes n :: nat
  assumes "n < 4294967296"
  shows "n mod 256 + 256 * (n div 256 mod 256) + 65536 * (n div 65536 mod 256) +
    16777216 * (n div 16777216 mod 256) = n"
proof -
  have d0: "n mod 256 + 256 * (n div 256) = n" by simp
  have d1: "n div 256 mod 256 + 256 * (n div 65536) = n div 256"
    using mod_mult_div_eq[of "n div 256" 256] by (simp add: div_mult2_eq[symmetric])
  have d2: "n div 65536 mod 256 + 256 * (n div 16777216) = n div 65536"
    using mod_mult_div_eq[of "n div 65536" 256] by (simp add: div_mult2_eq[symmetric])
  have last: "n div 16777216 < 256" using assms by (simp add: div_less_iff_less_mult)
  have "n div 16777216 mod 256 = n div 16777216" using last by simp
  with d0 d1 d2 show ?thesis by arith
qed

definition number_value :: "nat list \<Rightarrow> nat" where
  "number_value bytes = foldr (\<lambda>byte rest. byte + 256 * rest) bytes 0"

lemma number_value_number:
  "n < 4294967296 \<Longrightarrow> number_value (number n) = n"
  using number_reconstruct[of n]
  by (simp add: number_value_def number_def algebra_simps)

lemma number_injective:
  assumes "a < 4294967296" "b < 4294967296" "number a = number b"
  shows "a = b"
proof -
  have "number_value (number a) = number_value (number b)" using assms(3) by simp
  then show ?thesis using number_value_number[OF assms(1)] number_value_number[OF assms(2)] by simp
qed

fun encode :: "tree \<Rightarrow> nat list" where
  "encode (Atom n) = 0 # number n"
| "encode (Pair a b) = 1 # (encode a @ encode b)"

lemma prefix_unique:
  "bounded a \<Longrightarrow> bounded b \<Longrightarrow> encode a @ xs = encode b @ ys \<Longrightarrow> a = b \<and> xs = ys"
proof (induction a arbitrary: b xs ys)
  case (Atom n)
  note assumptions = Atom.prems
  show ?case
  proof (cases b)
    case (Atom m)
    have bytes: "number n = number m \<and> xs = ys" using assumptions(3) Atom
      by (simp add: number_def)
    have bn: "n < 4294967296" using assumptions(1) by simp
    have bm: "m < 4294967296" using assumptions(2) Atom by simp
    have "n = m" by (rule number_injective[OF bn bm bytes[THEN conjunct1]])
    with Atom bytes show ?thesis by simp
  next
    case (Pair l r)
    with assumptions(3) show ?thesis by simp
  qed
next
  case (Pair l r)
  note assumptions = Pair.prems
  have bl: "bounded l" and br: "bounded r" using assumptions(1) by simp_all
  show ?case
  proof (cases b)
    case (Atom n)
    with assumptions(3) show ?thesis by simp
  next
    case (Pair l' r')
    have bl': "bounded l'" and br': "bounded r'" using assumptions(2) Pair by simp_all
    have same: "encode l @ (encode r @ xs) = encode l' @ (encode r' @ ys)"
      using assumptions(3) Pair by (simp add: append_assoc)
    have first: "l = l' \<and> encode r @ xs = encode r' @ ys"
      by (rule Pair.IH(1)[OF bl bl' same])
    have second: "r = r' \<and> xs = ys"
      by (rule Pair.IH(2)[OF br br' first[THEN conjunct2]])
    show ?thesis using Pair first second by simp
  qed
qed

lemma encode_injective:
  "bounded a \<Longrightarrow> bounded b \<Longrightarrow> encode a = encode b \<Longrightarrow> a = b"
  using prefix_unique[of a b "[]" "[]"] by simp

fun list_tree :: "tree list \<Rightarrow> tree" where
  "list_tree [] = Atom 0"
| "list_tree (x # xs) = Pair x (list_tree xs)"

definition node :: "nat \<Rightarrow> tree list \<Rightarrow> tree" where
  "node tag fields = Pair (Atom tag) (list_tree fields)"

lemma list_tree_inj [simp]: "list_tree a = list_tree b \<longleftrightarrow> a = b"
  by (induction a arbitrary: b; case_tac b) simp_all

lemma node_inj [simp]: "node a xs = node b ys \<longleftrightarrow> a = b \<and> xs = ys"
  by (simp add: node_def)

datatype scalar_type = BooleanSort | WordSort
fun sort_tree :: "scalar_type \<Rightarrow> tree" where
  "sort_tree BooleanSort = Atom 0"
| "sort_tree WordSort = Atom 1"

text \<open>Comparison codes follow the declaration order of the comparison datatype.\<close>
fun comparison_code :: "Symbolic_Semantics.comparison \<Rightarrow> nat" where
  "comparison_code Symbolic_Semantics.Equal = 0"
| "comparison_code Symbolic_Semantics.Unequal = 1"
| "comparison_code Symbolic_Semantics.Less = 2"
| "comparison_code Symbolic_Semantics.LessEqual = 3"
| "comparison_code Symbolic_Semantics.Greater = 4"
| "comparison_code Symbolic_Semantics.GreaterEqual = 5"

lemma comparison_code_inj [simp]: "comparison_code a = comparison_code b \<longleftrightarrow> a = b"
  by (cases a; cases b) simp_all

fun value_tree :: "('w \<Rightarrow> nat) \<Rightarrow> 'w Symbolic_Semantics.expression \<Rightarrow> tree" where
  "value_tree word (Symbolic_Semantics.Literal b) = node 2 [Atom (if b then 1 else 0)]"
| "value_tree word (Symbolic_Semantics.Constant w) = node 3 [Atom (word w)]"
| "value_tree word (Symbolic_Semantics.Parameter n) = node 4 [Atom n]"
| "value_tree word (Symbolic_Semantics.Choose c a b) = node 5 [value_tree word c, value_tree word a, value_tree word b]"
| "value_tree word (Symbolic_Semantics.Negation v) = node 32 [value_tree word v]"
| "value_tree word (Symbolic_Semantics.Compare c a b) =
    node 33 [Atom (comparison_code c), value_tree word a, value_tree word b]"

fun returned_tree :: "('w \<Rightarrow> nat) \<Rightarrow> 'w Symbolic_Semantics.returned \<Rightarrow> tree" where
  "returned_tree word (Symbolic_Semantics.Success v) = node 6 [value_tree word v]"
| "returned_tree word (Symbolic_Semantics.Refusal v) = node 7 [value_tree word v]"
| "returned_tree word (Symbolic_Semantics.ResultBranch c a b) = node 8 [value_tree word c, returned_tree word a, returned_tree word b]"

fun observation_tree :: "('w \<Rightarrow> nat) \<Rightarrow> 'w Symbolic_Semantics.observation \<Rightarrow> tree" where
  "observation_tree word (Symbolic_Semantics.Pair result after) = node 9 [returned_tree word result, value_tree word after]"
| "observation_tree word (Symbolic_Semantics.Branch c a b) = node 10 [value_tree word c, observation_tree word a, observation_tree word b]"

fun program_tree :: "('w \<Rightarrow> nat) \<Rightarrow> ('a \<Rightarrow> tree) \<Rightarrow> ('w, 'a) Symbolic_Semantics.program \<Rightarrow> tree" where
  "program_tree word finish (Symbolic_Semantics.Done result) = node 11 [finish result]"
| "program_tree word finish (Symbolic_Semantics.ProgramBranch c a b) = node 12 [value_tree word c, program_tree word finish a, program_tree word finish b]"
| "program_tree word finish (Symbolic_Semantics.Call identity args next) = node 13 [Atom identity, list_tree (map (value_tree word) args), program_tree word finish next]"
| "program_tree word finish (Symbolic_Semantics.CallCell identity args yes no) = node 14 [Atom identity, list_tree (map (value_tree word) args), program_tree word finish yes, program_tree word finish no]"

datatype 'w body = ScalarBody scalar_type "('w, 'w Symbolic_Semantics.expression) Symbolic_Semantics.program"
  | CellBody scalar_type "('w, 'w Symbolic_Semantics.observation) Symbolic_Semantics.program"
fun body_tree :: "('w \<Rightarrow> nat) \<Rightarrow> 'w body \<Rightarrow> tree" where
  "body_tree word (ScalarBody ty code) = node 15 [sort_tree ty, program_tree word (value_tree word) code]"
| "body_tree word (CellBody ty code) = node 16 [sort_tree ty, program_tree word (observation_tree word) code]"

datatype 'w entry = Entry nat "scalar_type list" "'w body"
fun definition_tree :: "('w \<Rightarrow> nat) \<Rightarrow> 'w entry \<Rightarrow> tree" where
  "definition_tree word (Entry identity params body) = node 17 [Atom identity, list_tree (map sort_tree params), body_tree word body]"

text \<open>Schema two adds value tags 32 and 33. A contract without them keeps schema one and its bytes.\<close>
fun widened_value :: "'w Symbolic_Semantics.expression \<Rightarrow> bool" where
  "widened_value (Symbolic_Semantics.Choose c a b) = (widened_value c \<or> widened_value a \<or> widened_value b)"
| "widened_value (Symbolic_Semantics.Negation _) = True"
| "widened_value (Symbolic_Semantics.Compare _ _ _) = True"
| "widened_value _ = False"

fun widened_returned :: "'w Symbolic_Semantics.returned \<Rightarrow> bool" where
  "widened_returned (Symbolic_Semantics.Success v) = widened_value v"
| "widened_returned (Symbolic_Semantics.Refusal v) = widened_value v"
| "widened_returned (Symbolic_Semantics.ResultBranch c a b) =
    (widened_value c \<or> widened_returned a \<or> widened_returned b)"

fun widened_observation :: "'w Symbolic_Semantics.observation \<Rightarrow> bool" where
  "widened_observation (Symbolic_Semantics.Pair result after) = (widened_returned result \<or> widened_value after)"
| "widened_observation (Symbolic_Semantics.Branch c a b) =
    (widened_value c \<or> widened_observation a \<or> widened_observation b)"

fun widened_program :: "('a \<Rightarrow> bool) \<Rightarrow> ('w, 'a) Symbolic_Semantics.program \<Rightarrow> bool" where
  "widened_program finish (Symbolic_Semantics.Done result) = finish result"
| "widened_program finish (Symbolic_Semantics.ProgramBranch c a b) =
    (widened_value c \<or> widened_program finish a \<or> widened_program finish b)"
| "widened_program finish (Symbolic_Semantics.Call identity args next) =
    (list_ex widened_value args \<or> widened_program finish next)"
| "widened_program finish (Symbolic_Semantics.CallCell identity args yes no) =
    (list_ex widened_value args \<or> widened_program finish yes \<or> widened_program finish no)"

fun widened_body :: "'w body \<Rightarrow> bool" where
  "widened_body (ScalarBody ty code) = widened_program widened_value code"
| "widened_body (CellBody ty code) = widened_program widened_observation code"

fun widened_entry :: "'w entry \<Rightarrow> bool" where
  "widened_entry (Entry identity params body) = widened_body body"

definition wire_schema :: "'w entry list \<Rightarrow> nat" where
  "wire_schema entries = (if list_ex widened_entry entries then 2 else 1)"

definition module_tree :: "('w \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> 'w entry list \<Rightarrow> tree" where
  "module_tree word root entries =
    node 18 [Atom (wire_schema entries), Atom 1, Atom root, list_tree (map (definition_tree word) entries)]"

lemma sort_tree_inj [simp]: "sort_tree a = sort_tree b \<longleftrightarrow> a = b"
  by (cases a; cases b) auto

lemma value_tree_inj:
  "inj word \<Longrightarrow> value_tree word a = value_tree word b \<longleftrightarrow> a = b"
  by (induction a arbitrary: b; case_tac b) (auto simp: inj_eq)

lemma returned_tree_inj:
  "inj word \<Longrightarrow> returned_tree word a = returned_tree word b \<longleftrightarrow> a = b"
  by (induction a arbitrary: b; case_tac b) (auto simp: value_tree_inj)

lemma observation_tree_inj:
  "inj word \<Longrightarrow> observation_tree word a = observation_tree word b \<longleftrightarrow> a = b"
  by (induction a arbitrary: b; case_tac b) (auto simp: value_tree_inj returned_tree_inj)

lemma program_tree_inj:
  assumes "inj word" "inj finish"
  shows "program_tree word finish a = program_tree word finish b \<longleftrightarrow> a = b"
proof -
  have value_injective: "inj (value_tree word)" using assms by (auto simp: inj_def value_tree_inj)
  show ?thesis using assms
    by (induction a arbitrary: b; case_tac b) (auto simp: inj_eq value_injective value_tree_inj)
qed

lemma body_tree_inj:
  assumes "inj word"
  shows "body_tree word a = body_tree word b \<longleftrightarrow> a = b"
proof -
  have vi: "inj (value_tree word)" using assms by (auto simp: inj_def value_tree_inj)
  have oi: "inj (observation_tree word)" using assms by (auto simp: inj_def observation_tree_inj)
  show ?thesis using assms by (cases a; cases b) (simp_all add: program_tree_inj vi oi)
qed

lemma definition_tree_inj:
  assumes "inj word"
  shows "definition_tree word a = definition_tree word b \<longleftrightarrow> a = b"
proof -
  have si: "inj sort_tree" by (simp add: inj_def)
  show ?thesis using assms by (cases a; cases b) (simp add: body_tree_inj si)
qed

lemma module_tree_inj:
  assumes "inj word"
  shows "module_tree word ra a = module_tree word rb b \<longleftrightarrow> ra = rb \<and> a = b"
proof -
  have "inj (definition_tree word)" using assms by (auto simp: inj_def definition_tree_inj)
  then show ?thesis by (auto simp: module_tree_def)
qed

lemma module_encode_inj:
  assumes "inj word" "bounded (module_tree word ra a)" "bounded (module_tree word rb b)"
    "encode (module_tree word ra a) = encode (module_tree word rb b)"
  shows "ra = rb \<and> a = b"
  using encode_injective[OF assms(2-4)] module_tree_inj[OF assms(1)] by simp

lemma byte_bound: "byte \<in> set (encode tree) \<Longrightarrow> byte < 256"
  by (induction tree) (auto simp: number_def)

hide_type (open) tree scalar_type body entry
hide_const (open) Atom Pair bounded number number_value encode list_tree node BooleanSort WordSort sort_tree
  comparison_code value_tree returned_tree observation_tree program_tree ScalarBody CellBody body_tree Entry
  definition_tree widened_value widened_returned widened_observation widened_program widened_body widened_entry
  wire_schema module_tree
end
