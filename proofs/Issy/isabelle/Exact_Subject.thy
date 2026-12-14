theory Exact_Subject
  imports Main
begin

datatype program = Parameter nat

fun evaluate :: "program \<Rightarrow> bool list \<Rightarrow> bool option" where
  "evaluate (Parameter i) environment =
    (if i < length environment then Some (environment ! i) else None)"

fun index_bytes :: "nat \<Rightarrow> nat list" where
  "index_bytes 0 = [102, 122, 101, 114, 111]"
| "index_bytes (Suc i) = [40, 102, 115, 117, 99, 32] @ index_bytes i @ [41]"

fun quote :: "program \<Rightarrow> nat list" where
  "quote (Parameter i) = [40, 112, 97, 114, 97, 109, 32] @ index_bytes i @ [41]"

definition subject :: program where "subject = Parameter 1"
definition arity :: nat where "arity = 2"

lemma subject_exact: "evaluate subject [first, second] = Some second"
  by (simp add: subject_def)

definition environments :: "bool list list" where
  "environments = [[False, False], [False, True], [True, False], [True, True]]"

definition outcomes :: "nat list" where
  "outcomes = map (\<lambda>environment.
     case evaluate subject environment of None \<Rightarrow> 2
     | Some value \<Rightarrow> if value then 1 else 0) environments"

definition certificate :: "nat list" where
  "certificate = [73, 83, 83, 89, 1, arity, length (quote subject)] @ quote subject @ outcomes"

lemma certificate_exact:
  "certificate = [73, 83, 83, 89, 1, 2, 20, 40, 112, 97, 114, 97, 109, 32,
    40, 102, 115, 117, 99, 32, 102, 122, 101, 114, 111, 41, 41, 0, 1, 0, 1]"
  by (simp add: certificate_def subject_def arity_def outcomes_def environments_def)

ML \<open>
  val selected = [@{thm subject_exact}, @{thm certificate_exact}];
  val _ = if null (Thm_Deps.all_oracles selected) then () else error "unexpected proof oracle";
  val values = Code_Evaluation.dynamic_value_strict @{context} @{term certificate}
    |> HOLogic.dest_list |> map (HOLogic.dest_number #> snd);
  val packet = values |> map Char.chr |> String.implode;
  val _ = Export.export @{theory} (Path.explode_binding0 "certificate.bin") [XML.Text packet];
  val propositions = selected |> map (Thm.full_prop_of #> Syntax.string_of_term @{context} #> YXML.parse_body #> XML.content_of)
    |> space_implode "\n";
  val _ = Export.export @{theory} (Path.explode_binding0 "propositions.txt") [XML.Text propositions];
\<close>

end
