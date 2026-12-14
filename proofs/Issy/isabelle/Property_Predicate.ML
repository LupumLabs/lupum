structure Issy_Predicate =
struct

open Issy_Property

datatype predicate = AfterEquals of value | ReturnedEquals of returned
  | Both of predicate * predicate | Guard of value * predicate | Alternative of bool * predicate;

val refusal_message =
  "Lean guarded reconstruction requires observation equalities, conjunctions, entry guards and result alternatives";
fun refuse () = error refusal_message;

fun quotation entries returned after subject =
  let
    val admit = budget ();
    val (read_value, read_result, _) = readers entries admit refusal_message;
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
           if left aconv after then AfterEquals (read_value (depth + 1) right)
           else if left aconv returned then ReturnedEquals (read_result (depth + 1) right)
           else refuse ()
       | _ => refuse ());
  in claim 0 subject end;

fun predicateT wordT = Type (@{type_name Symbolic_Predicate.postcondition}, [wordT]);
fun reify wordT (AfterEquals term) =
      construct @{const_name Symbolic_Predicate.AfterEquals} (predicateT wordT) [reify_value wordT term]
  | reify wordT (ReturnedEquals term) =
      construct @{const_name Symbolic_Predicate.ReturnedEquals} (predicateT wordT) [reify_returned wordT term]
  | reify wordT (Both (left, right)) =
      construct @{const_name Symbolic_Predicate.Both} (predicateT wordT) [reify wordT left, reify wordT right]
  | reify wordT (Guard (condition, claim)) =
      construct @{const_name Symbolic_Predicate.Guard} (predicateT wordT) [reify_value wordT condition, reify wordT claim]
  | reify wordT (Alternative (success, claim)) =
      construct @{const_name Symbolic_Predicate.Alternative} (predicateT wordT)
        [if success then @{term True} else @{term False}, reify wordT claim];

fun proposition scalar entries returned after (AfterEquals term) =
      HOLogic.mk_eq (after, checked (scalar_type scalar) (value entries term))
  | proposition scalar entries returned after (ReturnedEquals term) =
      HOLogic.mk_eq (returned, Issy_Symbolic.returned (scalar_type scalar) entries term)
  | proposition scalar entries returned after (Both (left, right)) =
      HOLogic.mk_conj (proposition scalar entries returned after left, proposition scalar entries returned after right)
  | proposition scalar entries returned after (Guard (condition, claim)) =
      HOLogic.mk_imp (checked HOLogic.boolT (value entries condition), proposition scalar entries returned after claim)
  | proposition scalar entries returned after (Alternative (success, claim)) =
      let val tag = Const (@{const_name isl}, fastype_of returned --> HOLogic.boolT) $ returned
      in HOLogic.mk_imp (if success then tag else HOLogic.mk_not tag,
        proposition scalar entries returned after claim) end;

fun json (AfterEquals term) = node "after" [json_value term]
  | json (ReturnedEquals term) = node "returned" [json_returned term]
  | json (Both (left, right)) = node "both" [json left, json right]
  | json (Guard (condition, claim)) = node "guard" [json_value condition, json claim]
  | json (Alternative (success, claim)) = node "alt" [if success then "true" else "false", json claim];

fun prepare wordT scalar arity bindings source lthy =
  let
    val (ctxt, original, entries, returned, after) = read_subject arity bindings source refuse lthy;
    val body = quotation entries returned after (HOLogic.dest_Trueprop original);
    val candidate = proposition scalar entries returned after body;
    fun close label theorem = closed label (fold_rev (Thm.forall_intr o Thm.cterm_of ctxt o Free) bindings theorem);
    val anchor = close "property anchor" (Goal.prove ctxt [] []
      (HOLogic.mk_Trueprop (HOLogic.mk_eq (HOLogic.dest_Trueprop original, candidate)))
      (fn {context, ...} => HEADGOAL (simp_tac (context addsimps @{thms max_def}))));
    val inputs = HOLogic.mk_list (scalarT wordT)
      (map (fn term => embed_scalar wordT (scalar_of (fastype_of term)) $ term) entries);
    val observation = embed wordT (CellResult scalar) (HOLogic.mk_prod (returned, after));
    val interpreted = construct @{const_name Symbolic_Predicate.eval_predicate} (optionT HOLogic.boolT)
      [inputs, observation, reify wordT body];
    val interpretation = close "property interpretation" (Goal.prove ctxt [] []
      (HOLogic.mk_Trueprop (HOLogic.mk_eq (interpreted, some candidate)))
      (fn {context, ...} => Clasimp.auto_tac
        (fold Splitter.add_split @{thms sum.split}
          (context addsimps @{thms Symbolic_Semantics.embed_cell_def
            Symbolic_Predicate.mapped_success Symbolic_Predicate.mapped_refusal inj_def isl_map_sum}))));
    val tree = construct @{const_name Symbolic_Predicate.predicate_contract_tree} @{typ Symbolic_Wire.tree}
      [word_embedding wordT ctxt,
       HOLogic.mk_list @{typ Symbolic_Wire.scalar_type} (map (Issy_Wire.sort o scalar_of o fastype_of) entries),
       Issy_Wire.sort scalar, reify wordT body];
  in publish bindings original anchor interpretation tree @{thms Symbolic_Predicate.predicate_contract_tree_def}
    "property-predicate.txt" (json body) lthy end;

end;
