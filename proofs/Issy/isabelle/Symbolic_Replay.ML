(* Check term construction against the reified HOL program before using it. *)
structure Issy_Symbolic_Replay =
struct

open Issy_Symbolic;

datatype result = ScalarResult of scalar | CellResult of scalar;

fun scalarT wordT = Type (@{type_name Symbolic_Semantics.scalar}, [wordT]);
fun expressionT wordT = Type (@{type_name Symbolic_Semantics.expression}, [wordT]);
fun returnedT wordT = Type (@{type_name Symbolic_Semantics.returned}, [wordT]);
fun observationT wordT = Type (@{type_name Symbolic_Semantics.observation}, [wordT]);
fun outcomeT wordT = Type (@{type_name Symbolic_Semantics.outcome}, [wordT]);
fun optionT typ = Type (@{type_name option}, [typ]);
fun programT wordT typ = Type (@{type_name Symbolic_Semantics.program}, [wordT, typ]);

fun construct name typ arguments = list_comb
  (Const (name, fold_rev (curry (op -->)) (map fastype_of arguments) typ), arguments);
fun some term = construct @{const_name Some} (optionT (fastype_of term)) [term];
fun natural index = HOLogic.mk_number HOLogic.natT index;

fun reify_comparison comparison = Const ((case comparison of
    Equal => @{const_name Symbolic_Semantics.Equal}
  | Unequal => @{const_name Symbolic_Semantics.Unequal}
  | Less => @{const_name Symbolic_Semantics.Less}
  | LessEqual => @{const_name Symbolic_Semantics.LessEqual}
  | Greater => @{const_name Symbolic_Semantics.Greater}
  | GreaterEqual => @{const_name Symbolic_Semantics.GreaterEqual}), @{typ Symbolic_Semantics.comparison});

fun reify_value wordT (Literal literal) =
      construct @{const_name Symbolic_Semantics.Literal} (expressionT wordT)
        [if literal then @{term True} else @{term False}]
  | reify_value wordT (Word digits) =
      construct @{const_name Symbolic_Semantics.Constant} (expressionT wordT)
        [checked wordT (value [] (Word digits))]
  | reify_value wordT (Parameter index) =
      construct @{const_name Symbolic_Semantics.Parameter} (expressionT wordT) [natural index]
  | reify_value wordT (Choose (condition, yes, no)) =
      construct @{const_name Symbolic_Semantics.Choose} (expressionT wordT)
        (map (reify_value wordT) [condition, yes, no])
  | reify_value wordT (Negation inner) =
      construct @{const_name Symbolic_Semantics.Negation} (expressionT wordT) [reify_value wordT inner]
  | reify_value wordT (Compare (comparison, left, right)) =
      construct @{const_name Symbolic_Semantics.Compare} (expressionT wordT)
        [reify_comparison comparison, reify_value wordT left, reify_value wordT right];

fun reify_returned wordT (Success term) =
      construct @{const_name Symbolic_Semantics.Success} (returnedT wordT) [reify_value wordT term]
  | reify_returned wordT (Refusal term) =
      construct @{const_name Symbolic_Semantics.Refusal} (returnedT wordT) [reify_value wordT term]
  | reify_returned wordT (ResultBranch (condition, yes, no)) =
      construct @{const_name Symbolic_Semantics.ResultBranch} (returnedT wordT)
        [reify_value wordT condition, reify_returned wordT yes, reify_returned wordT no];

fun reify_observation wordT (Pair (result, after)) =
      construct @{const_name Symbolic_Semantics.Pair} (observationT wordT)
        [reify_returned wordT result, reify_value wordT after]
  | reify_observation wordT (Branch (condition, yes, no)) =
      construct @{const_name Symbolic_Semantics.Branch} (observationT wordT)
        [reify_value wordT condition, reify_observation wordT yes, reify_observation wordT no];

fun reify_program wordT reify typ (Done term) =
      construct @{const_name Symbolic_Semantics.Done} (programT wordT typ) [reify term]
  | reify_program wordT reify typ (ProgramBranch (condition, yes, no)) =
      construct @{const_name Symbolic_Semantics.ProgramBranch} (programT wordT typ)
        [reify_value wordT condition, reify_program wordT reify typ yes,
          reify_program wordT reify typ no]
  | reify_program wordT reify typ (Call (identity, arguments, next)) =
      construct @{const_name Symbolic_Semantics.Call} (programT wordT typ)
        [natural identity, HOLogic.mk_list (expressionT wordT) (map (reify_value wordT) arguments),
          reify_program wordT reify typ next]
  | reify_program wordT reify typ (CallCell (identity, arguments, yes, no)) =
      construct @{const_name Symbolic_Semantics.CallCell} (programT wordT typ)
        [natural identity, HOLogic.mk_list (expressionT wordT) (map (reify_value wordT) arguments),
          reify_program wordT reify typ yes, reify_program wordT reify typ no];

fun embed_scalar wordT scalar = Const
  ((case scalar of Bool => @{const_name Symbolic_Semantics.Boolean}
    | U32 => @{const_name Symbolic_Semantics.Word}), scalar_type scalar --> scalarT wordT);

fun embed wordT (ScalarResult scalar) term = embed_scalar wordT scalar $ term
  | embed wordT (CellResult scalar) term =
      construct @{const_name Symbolic_Semantics.embed_cell} (observation_type (scalarT wordT))
        [embed_scalar wordT scalar, term];

fun references (Done _) = []
  | references (ProgramBranch (_, yes, no)) = union (op =) (references yes) (references no)
  | references (Call (identity, _, next)) = insert (op =) identity (references next)
  | references (CallCell (identity, _, yes, no)) =
      insert (op =) identity (union (op =) (references yes) (references no));

fun scalar_of typ =
  if typ = HOLogic.boolT then Bool
  else if typ = scalar_type U32 then U32
  else error "unsupported symbolic scalar type";

fun helper_environment wordT ctxt body =
  let
    val argumentsT = HOLogic.listT (scalarT wordT);
    val runnerT = argumentsT --> optionT (outcomeT wordT);
    val environmentT = HOLogic.natT --> runnerT;
    fun parse typ source = Syntax.check_term ctxt (Type.constraint typ (Syntax.parse_term ctxt source));
    fun runner identity =
      let
        val helper = Proof_Context.read_const {proper = true, strict = true} ctxt (summary_name identity);
        val types = map scalar_of (binder_types (fastype_of helper));
        val resultT = body_type (fastype_of helper);
        val result = (case try HOLogic.dest_prodT resultT of
            SOME (_, payloadT) =>
              if resultT = observation_type payloadT then CellResult (scalar_of payloadT)
              else error "unsupported symbolic cell type"
          | NONE => ScalarResult (scalar_of resultT));
        val names = map_index (fn (index, _) => "x" ^ string_of_int index) types;
        fun injection Bool = "Symbolic_Semantics.Boolean"
          | injection U32 = "Symbolic_Semantics.Word";
        val pattern = "[" ^ commas (map2 (fn scalar => fn name => injection scalar ^ " " ^ name) types names) ^ "]";
        val call = "(" ^ space_implode " " (fst (Term.dest_Const helper) :: names) ^ ")";
        val output = (case result of
            ScalarResult scalar => "Symbolic_Semantics.Scalar (" ^ injection scalar ^ " " ^ call ^ ")"
          | CellResult scalar => "Symbolic_Semantics.Cell (Symbolic_Semantics.embed_cell " ^
              injection scalar ^ " " ^ call ^ ")");
      in parse runnerT ("(\<lambda>values. case values of " ^ pattern ^ " \<Rightarrow> Some (" ^
          output ^ ") | _ \<Rightarrow> None)") end;
    fun install identity environment = construct @{const_name fun_upd} environmentT
      [environment, natural identity, runner identity];
  in fold install (references body) (parse environmentT "(\<lambda>identity values. None)") end;

(* Capture the semantic rules before generated helper definitions enter simp. *)
val semantics = simpset_of (@{context}
  addsimps @{thms Symbolic_Semantics.embed_cell_def if_distrib Let_def});

fun refuse message =
  let
    val plain = XML.content_of (YXML.parse_body message);
    fun prefix _ [] acc = implode (rev acc)
      | prefix remaining (symbol :: rest) acc =
          if size symbol > remaining then implode (rev acc)
          else prefix (remaining - size symbol) rest (symbol :: acc);
    val preview = if size plain <= 4096 then plain
      else prefix 4096 (Symbol.explode plain) [] ^ "\n[interpretation diagnostic truncated at 4096 bytes]";
  in error ("Unverified symbolic interpretation:\n" ^ preview) end;

fun replay wordT result interpret reify typ evaluator ctxt entries body =
  let
    val candidate = program interpret ctxt entries body;
    val normal = Simplifier.rewrite (put_simpset HOL_basic_ss ctxt addsimps @{thms if_True if_False})
      (Thm.cterm_of ctxt candidate);
    val rhs = Thm.term_of (Thm.rhs_of normal);
    fun input term = embed_scalar wordT (scalar_of (fastype_of term)) $ term;
    val inputs = HOLogic.mk_list (scalarT wordT) (map input entries);
    val expected = some (embed wordT result rhs);
    val outputT = fastype_of expected;
    val value_eval = Const (evaluator, HOLogic.listT (scalarT wordT) --> typ --> outputT);
    val original = construct @{const_name Symbolic_Semantics.eval_program} outputT
      [value_eval, helper_environment wordT ctxt body, inputs,
        reify_program wordT reify typ body];
    val proposition = HOLogic.mk_Trueprop (HOLogic.mk_eq (original, expected));
    val equation = Goal.prove ctxt [] [] proposition (fn {context, ...} =>
      Clasimp.auto_tac (fold Splitter.add_split @{thms sum.split prod.split}
        (put_simpset semantics context)))
      handle ERROR message => refuse message;
    val closed = fold_rev (Thm.forall_intr o Thm.cterm_of ctxt) entries equation;
    val claim = Thm.full_prop_of closed;
    val _ = if Thm.nprems_of closed = 0 andalso null (Thm.hyps_of closed)
      andalso null (Term.add_frees claim []) andalso null (Term.add_vars claim [])
      andalso null (Term.add_tfrees claim []) andalso null (Term.add_tvars claim [])
      andalso not (Thm_Deps.has_skip_proof [closed]) then ()
      else error "unfinished symbolic interpretation";
  in (rhs, closed) end;

fun observation wordT scalar =
  replay wordT (CellResult scalar) (Issy_Symbolic.observation scalar)
    (reify_observation wordT) (observationT wordT) @{const_name Symbolic_Semantics.eval_observation};

fun scalar wordT scalar =
  replay wordT (ScalarResult scalar)
    (fn entries => checked (scalar_type scalar) o value entries)
    (reify_value wordT) (expressionT wordT) @{const_name Symbolic_Semantics.eval_value};

fun define_helpers wordT helpers lthy =
  let
    fun define helper lthy =
      let
        val (identity, types, check) = (case helper of
            ScalarHelper (typ, (identity, types, body)) =>
              (identity, types, fn ctxt => fn entries => scalar wordT typ ctxt entries body)
          | CellHelper (typ, (identity, types, body)) =>
              (identity, types, fn ctxt => fn entries => observation wordT typ ctxt entries body));
        val entries = parameters types;
        val (body, interpretation) = check lthy entries;
        val name = summary_name identity;
        val (_, next) = Local_Theory.define
          ((Binding.name name, NoSyn), ((Binding.name (name ^ "_def"), @{attributes [simp]}),
            fold_rev Term.lambda entries body)) lthy;
        val (_, next) = Local_Theory.note
          ((Binding.name (name ^ "_interpretation"), []), [interpretation]) next;
      in next end;
  in fold define helpers lthy end;

end;
