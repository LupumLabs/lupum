(* Two-cell observations are replayed against their reified program, and two-cell claims are
   read, anchored, interpreted and encoded before any Lean proof. HOL proves no property of
   the generated function here. *)
structure Issy_Two_Cell =
struct

open Issy_Symbolic
open Issy_Symbolic_Replay

datatype observation2 = Triple of returned * value * value
  | Branch2 of value * observation2 * observation2;

fun cellsT typ = HOLogic.mk_prodT (returned_type typ, HOLogic.mk_prodT (typ, typ));
fun observation2T wordT = Type (@{type_name Symbolic_Two_Cell.observation2}, [wordT]);
fun root2T wordT = Type (@{type_name Symbolic_Two_Cell.root2}, [wordT]);

(* The Rust result, then the final values of both cells in source order. *)
fun observation2 scalar entries (Triple (result, first, second)) =
      let val typ = scalar_type scalar
      in HOLogic.mk_prod (returned typ entries result,
        HOLogic.mk_prod (checked typ (value entries first), checked typ (value entries second))) end
  | observation2 scalar entries (Branch2 (condition, yes, no)) =
      branch (value entries condition) (observation2 scalar entries yes) (observation2 scalar entries no);

fun reify_observation2 wordT (Triple (result, first, second)) =
      construct @{const_name Symbolic_Two_Cell.Triple} (observation2T wordT)
        [reify_returned wordT result, reify_value wordT first, reify_value wordT second]
  | reify_observation2 wordT (Branch2 (condition, yes, no)) =
      construct @{const_name Symbolic_Two_Cell.Branch2} (observation2T wordT)
        [reify_value wordT condition, reify_observation2 wordT yes, reify_observation2 wordT no];

fun embed_cells wordT scalar term =
  construct @{const_name Symbolic_Two_Cell.embed_cells} (cellsT (scalarT wordT))
    [embed_scalar wordT scalar, term];

(* Capture the semantic rules before generated helper definitions enter simp. *)
val semantics = simpset_of (@{context}
  addsimps @{thms Symbolic_Two_Cell.embed_cells_def if_distrib Let_def});

fun closed_equation label theorem =
  let val claim = Thm.full_prop_of theorem
  in
    if Thm.nprems_of theorem = 0 andalso null (Thm.hyps_of theorem)
      andalso null (Term.add_frees claim []) andalso null (Term.add_vars claim [])
      andalso null (Term.add_tfrees claim []) andalso null (Term.add_tvars claim [])
      andalso not (Thm_Deps.has_skip_proof [theorem]) then theorem
    else error ("unfinished " ^ label)
  end;

fun replay wordT scalar ctxt entries body =
  let
    val candidate = program (observation2 scalar) ctxt entries body;
    val normal = Simplifier.rewrite (put_simpset HOL_basic_ss ctxt addsimps @{thms if_True if_False})
      (Thm.cterm_of ctxt candidate);
    val rhs = Thm.term_of (Thm.rhs_of normal);
    fun input term = embed_scalar wordT (scalar_of (fastype_of term)) $ term;
    val inputs = HOLogic.mk_list (scalarT wordT) (map input entries);
    val expected = some (embed_cells wordT scalar rhs);
    val outputT = fastype_of expected;
    val evaluator = Const (@{const_name Symbolic_Two_Cell.eval_observation2},
      HOLogic.listT (scalarT wordT) --> observation2T wordT --> outputT);
    val original = construct @{const_name Symbolic_Semantics.eval_program} outputT
      [evaluator, helper_environment wordT ctxt body, inputs,
        reify_program wordT (reify_observation2 wordT) (observation2T wordT) body];
    val proposition = HOLogic.mk_Trueprop (HOLogic.mk_eq (original, expected));
    val equation = Goal.prove ctxt [] [] proposition (fn {context, ...} =>
      Clasimp.auto_tac (fold Splitter.add_split @{thms sum.split prod.split}
        (put_simpset semantics context)))
      handle ERROR message => refuse message;
  in (rhs, closed_equation "two-cell interpretation" (fold_rev (Thm.forall_intr o Thm.cterm_of ctxt) entries equation)) end;

(* The two-cell root comes first; `issy_contract_helpers` lists the helpers newest first. *)
fun observation wordT scalar ctxt entries body =
  let
    val (summary, interpretation) = replay wordT scalar ctxt entries body;
    val root = construct @{const_name Symbolic_Two_Cell.Root2} (root2T wordT)
      [HOLogic.mk_list @{typ Symbolic_Wire.scalar_type} (map (Issy_Wire.sort o scalar_of o fastype_of) entries),
       Issy_Wire.sort scalar, reify_program wordT (reify_observation2 wordT) (observation2T wordT) body];
    val helpers = checked (HOLogic.listT (Issy_Wire.entryT wordT))
      (Syntax.read_term ctxt "issy_contract_helpers");
    val word = if wordT = HOLogic.unitT then Abs ("word", wordT, HOLogic.mk_number HOLogic.natT 0)
      else checked (wordT --> HOLogic.natT) (Syntax.read_term ctxt "(unat :: 32 word => nat)");
    val tree = construct @{const_name Symbolic_Two_Cell.module2_tree} @{typ Symbolic_Wire.tree}
      [word, root, helpers];
    val artifact = checked (HOLogic.listT HOLogic.natT) (Syntax.read_term ctxt "issy_contract_bytes");
    val proposition = HOLogic.mk_Trueprop (HOLogic.mk_conj
      (@{term Symbolic_Wire.bounded} $ tree, HOLogic.mk_eq (@{term Symbolic_Wire.encode} $ tree, artifact)));
    val equation = Goal.prove ctxt [] [] proposition (fn {context, ...} =>
      HEADGOAL (simp_tac (context addsimps
        (@{thms Symbolic_Two_Cell.module2_tree_def Symbolic_Two_Cell.wire_schema2_def Symbolic_Wire.node_def Symbolic_Wire.number_def}
          @ [Proof_Context.get_thm ctxt "issy_contract_helpers_def",
             Proof_Context.get_thm ctxt "issy_contract_bytes_def"]))))
      handle ERROR message => refuse message;
  in (summary, interpretation, closed_equation "two-cell wire agreement" equation) end;

datatype predicate = After of int * value | ReturnedEquals of returned
  | Both of predicate * predicate | Guard of value * predicate | Alternative of bool * predicate;

val refusal_message =
  "Lean two-cell reconstruction requires final and returned equalities, conjunctions, entry guards and result alternatives";
fun refuse_claim () = error refusal_message;

(* A final cell is named by its source position: the first final binding is cell 0. *)
fun quotation entries returned finals subject =
  let
    val admit = Issy_Property.budget ();
    val (read_value, read_result, _) = Issy_Property.readers entries admit refusal_message;
    fun alternative (Const (@{const_name isl}, _) $ tag) =
          if tag aconv returned then SOME true else NONE
      | alternative (Const (@{const_name Not}, _) $ (Const (@{const_name isl}, _) $ tag)) =
          if tag aconv returned then SOME false else NONE
      | alternative _ = NONE;
    fun claim depth term =
      (admit depth;
       case term of
         Const (@{const_name conj}, _) $ left $ right => Both (claim (depth + 1) left, claim (depth + 1) right)
       | Const (@{const_name implies}, _) $ condition $ body =>
           (case alternative condition of
             SOME success => Alternative (success, claim (depth + 1) body)
           | NONE => Guard (read_value (depth + 1) condition, claim (depth + 1) body))
       | Const (@{const_name HOL.eq}, _) $ left $ right =>
           let val index = find_index (fn final => final aconv left) finals
           in
             if index >= 0 then After (index, read_value (depth + 1) right)
             else if left aconv returned then ReturnedEquals (read_result (depth + 1) right)
             else refuse_claim ()
           end
       | _ => refuse_claim ());
  in claim 0 subject end;

fun predicate2T wordT = Type (@{type_name Symbolic_Two_Cell.postcondition2}, [wordT]);
fun reify wordT (After (index, term)) =
      construct @{const_name Symbolic_Two_Cell.After2} (predicate2T wordT) [natural index, reify_value wordT term]
  | reify wordT (ReturnedEquals term) =
      construct @{const_name Symbolic_Two_Cell.ReturnedEquals2} (predicate2T wordT) [reify_returned wordT term]
  | reify wordT (Both (left, right)) =
      construct @{const_name Symbolic_Two_Cell.Both2} (predicate2T wordT) [reify wordT left, reify wordT right]
  | reify wordT (Guard (condition, claim)) =
      construct @{const_name Symbolic_Two_Cell.Guard2} (predicate2T wordT)
        [reify_value wordT condition, reify wordT claim]
  | reify wordT (Alternative (success, claim)) =
      construct @{const_name Symbolic_Two_Cell.Alternative2} (predicate2T wordT)
        [if success then @{term True} else @{term False}, reify wordT claim];

fun proposition scalar entries returned finals (After (index, term)) =
      HOLogic.mk_eq (nth finals index, checked (scalar_type scalar) (value entries term))
  | proposition scalar entries returned finals (ReturnedEquals term) =
      HOLogic.mk_eq (returned, Issy_Symbolic.returned (scalar_type scalar) entries term)
  | proposition scalar entries returned finals (Both (left, right)) =
      HOLogic.mk_conj (proposition scalar entries returned finals left,
        proposition scalar entries returned finals right)
  | proposition scalar entries returned finals (Guard (condition, claim)) =
      HOLogic.mk_imp (checked HOLogic.boolT (value entries condition),
        proposition scalar entries returned finals claim)
  | proposition scalar entries returned finals (Alternative (success, claim)) =
      let val tag = Const (@{const_name isl}, fastype_of returned --> HOLogic.boolT) $ returned
      in HOLogic.mk_imp (if success then tag else HOLogic.mk_not tag,
        proposition scalar entries returned finals claim) end;

fun json (After (index, term)) = Issy_Property.node "after" [string_of_int index, Issy_Property.json_value term]
  | json (ReturnedEquals term) = Issy_Property.node "returned" [Issy_Property.json_returned term]
  | json (Both (left, right)) = Issy_Property.node "both" [json left, json right]
  | json (Guard (condition, claim)) = Issy_Property.node "guard" [Issy_Property.json_value condition, json claim]
  | json (Alternative (success, claim)) =
      Issy_Property.node "alt" [if success then "true" else "false", json claim];

(* Bindings: the entries, `returned`, then the finals of cell 0 and cell 1. *)
fun prepare wordT scalar arity bindings source lthy =
  let
    val _ = if length bindings = arity + 3 then () else error "invalid two-cell bindings";
    val (ctxt, original, entries, returned, first) =
      Issy_Property.read_subject arity bindings source refuse_claim lthy;
    val finals = [first, Free (nth bindings (arity + 2))];
    val body = quotation entries returned finals (HOLogic.dest_Trueprop original);
    val candidate = proposition scalar entries returned finals body;
    fun close label theorem =
      Issy_Property.closed label (fold_rev (Thm.forall_intr o Thm.cterm_of ctxt o Free) bindings theorem);
    val anchor = close "property anchor" (Goal.prove ctxt [] []
      (HOLogic.mk_Trueprop (HOLogic.mk_eq (HOLogic.dest_Trueprop original, candidate)))
      (fn {context, ...} => HEADGOAL (simp_tac context)));
    val inputs = HOLogic.mk_list (scalarT wordT)
      (map (fn term => embed_scalar wordT (scalar_of (fastype_of term)) $ term) entries);
    val observed = embed_cells wordT scalar (HOLogic.mk_prod (returned, HOLogic.mk_prod (nth finals 0, nth finals 1)));
    val interpreted = construct @{const_name Symbolic_Two_Cell.eval_predicate2} (optionT HOLogic.boolT)
      [inputs, observed, reify wordT body];
    val interpretation = close "property interpretation" (Goal.prove ctxt [] []
      (HOLogic.mk_Trueprop (HOLogic.mk_eq (interpreted, some candidate)))
      (fn {context, ...} => Clasimp.auto_tac
        (fold Splitter.add_split @{thms sum.split}
          (context addsimps @{thms Symbolic_Two_Cell.embed_cells_def Symbolic_Two_Cell.final_cell_def
            Symbolic_Predicate.mapped_success Symbolic_Predicate.mapped_refusal inj_def isl_map_sum}))));
    val tree = construct @{const_name Symbolic_Two_Cell.predicate2_contract_tree} @{typ Symbolic_Wire.tree}
      [Issy_Property.word_embedding wordT ctxt,
       HOLogic.mk_list @{typ Symbolic_Wire.scalar_type} (map (Issy_Wire.sort o scalar_of o fastype_of) entries),
       Issy_Wire.sort scalar, reify wordT body];
  in Issy_Property.publish bindings original anchor interpretation tree
    @{thms Symbolic_Two_Cell.predicate2_contract_tree_def Symbolic_Two_Cell.predicate2_tree.simps}
    "property-predicate.txt" (json body) lthy end;

end;
