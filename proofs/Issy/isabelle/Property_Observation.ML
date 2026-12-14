(* Exact observation properties are fixed before native proof execution. *)
structure Issy_Property =
struct

open Issy_Symbolic
open Issy_Symbolic_Replay

val refusal_message = "Lean property reconstruction requires an exact observation equation";
fun refuse () = error refusal_message;

fun observation_rhs returned after subject =
  let
    fun equation term = HOLogic.dest_eq term handle TERM _ => refuse ();
    fun projections first second =
      let
        val (left, right) = equation first;
        val (other_left, other_right) = equation second;
      in
        if left aconv returned andalso other_left aconv after then HOLogic.mk_prod (right, other_right)
        else if left aconv after andalso other_left aconv returned then HOLogic.mk_prod (other_right, right)
        else refuse ()
      end;
  in
    case subject of
      Const (@{const_name conj}, _) $ first $ second => projections first second
    | _ =>
        let val (left, right) = equation subject
        in if left aconv HOLogic.mk_prod (returned, after) then right else refuse () end
  end;

fun budget () =
  let
    val remaining = Unsynchronized.ref 4096;
    fun admit depth =
      if depth > 64 orelse !remaining = 0 then error "property quotation size limit"
      else remaining := !remaining - 1;
  in admit end;

fun readers entries admit failure =
  let
    fun reject () = error failure;
    fun choice read depth term =
      (case term of
        Const (@{const_name If}, _) $ condition $ yes $ no =>
          (read (depth + 1) condition, read (depth + 1) yes, read (depth + 1) no)
      | _ => reject ());
    fun scalar depth term =
      (admit depth;
       case term of
         Const (@{const_name True}, _) => Literal true
       | Const (@{const_name False}, _) => Literal false
       | Const (@{const_name Not}, _) $ inner =>
           Choose (scalar (depth + 1) inner, Literal false, Literal true)
       | Const (@{const_name conj}, _) $ left $ right =>
           Choose (scalar (depth + 1) left, scalar (depth + 1) right, Literal false)
       | Free _ =>
           let val index = find_index (fn entry => entry aconv term) entries
           in if index >= 0 then Parameter index else reject () end
       | Const (@{const_name If}, _) $ _ $ _ $ _ => Choose (choice scalar depth term)
       | Const (@{const_name HOL.eq}, _) $ left $ right => compare Equal depth left right
       | Const (@{const_name less}, _) $ left $ right => compare Less depth left right
       | Const (@{const_name less_eq}, _) $ left $ right => compare LessEqual depth left right
       | Const (@{const_name max}, _) $ left $ right =>
           (* max_def: the larger word, the right one on ties. *)
           Choose (compare LessEqual depth left right, scalar (depth + 1) right, scalar (depth + 1) left)
       | _ =>
           (case try HOLogic.dest_number term of
             SOME (typ, number) =>
               if typ = scalar_type U32 andalso number >= 0 andalso number < 4294967296
               then Word (string_of_int number) else reject ()
           | NONE => reject ()))
    and compare comparison depth left right =
      if fastype_of left = scalar_type U32 andalso fastype_of right = scalar_type U32
      then Compare (comparison, scalar (depth + 1) left, scalar (depth + 1) right) else reject ()
    and result depth term =
      (admit depth;
       case term of
         Const (@{const_name Inl}, _) $ value => Success (scalar (depth + 1) value)
       | Const (@{const_name Inr}, _) $ value => Refusal (scalar (depth + 1) value)
       | Const (@{const_name If}, _) $ condition $ yes $ no =>
           ResultBranch (scalar (depth + 1) condition, result (depth + 1) yes, result (depth + 1) no)
       | _ => reject ())
    and observation depth term =
      (admit depth;
       case term of
         Const (@{const_name Pair}, _) $ returned $ after =>
           Pair (result (depth + 1) returned, scalar (depth + 1) after)
       | Const (@{const_name If}, _) $ condition $ yes $ no =>
           Branch (scalar (depth + 1) condition, observation (depth + 1) yes, observation (depth + 1) no)
       | _ => reject ());
  in (scalar, result, observation) end;

fun quotation entries subject = #3 (readers entries (budget ()) refusal_message) 0 subject;

fun node tag arguments = "[\"" ^ tag ^ "\"," ^ commas arguments ^ "]";
fun json_value (Literal value) = node "lit" [if value then "true" else "false"]
  | json_value (Word number) = node "word" [number]
  | json_value (Parameter index) = node "param" [string_of_int index]
  | json_value (Choose (condition, yes, no)) = node "if" (map json_value [condition, yes, no])
  | json_value (Negation inner) = node "not" [json_value inner]
  | json_value (Compare (comparison, left, right)) =
      node (case comparison of Equal => "eq" | Unequal => "ne" | Less => "lt" | LessEqual => "le"
        | Greater => "gt" | GreaterEqual => "ge") (map json_value [left, right]);
fun json_returned (Success value) = node "ok" [json_value value]
  | json_returned (Refusal value) = node "err" [json_value value]
  | json_returned (ResultBranch (condition, yes, no)) =
      node "if" [json_value condition, json_returned yes, json_returned no];
fun json_observation (Pair (returned, after)) = node "pair" [json_returned returned, json_value after]
  | json_observation (Branch (condition, yes, no)) =
      node "if" [json_value condition, json_observation yes, json_observation no];

fun closed label theorem =
  let val claim = Thm.full_prop_of theorem
  in
    if Thm.nprems_of theorem = 0 andalso null (Thm.hyps_of theorem)
      andalso null (Term.add_frees claim []) andalso null (Term.add_vars claim [])
      andalso null (Term.add_tfrees claim []) andalso null (Term.add_tvars claim [])
      andalso not (Thm_Deps.has_skip_proof [theorem]) then theorem
    else error ("unfinished " ^ label)
  end;

fun define name body = Local_Theory.define
  ((Binding.name name, NoSyn), ((Binding.name (name ^ "_def"), []), body));

fun read_subject arity bindings source reject lthy =
  let
    val (fixed, ctxt) = Proof_Context.add_fixes
      (map (fn (name, typ) => (Binding.name name, SOME typ, NoSyn)) bindings) lthy;
    val _ = if fixed = map fst bindings then () else error "property observation names were renamed";
    val position = Syntax.read_input_pos source;
    val proposition = Syntax.read_prop ctxt source
      handle ERROR message => error (message ^ "\nWhile elaborating proposition" ^ Position.here position);
    val _ = if forall (member (op =) bindings) (Term.add_frees proposition [])
      andalso null (Term.add_vars proposition []) andalso null (Term.add_tvars proposition [])
      andalso null (Term.add_tfrees proposition []) then ()
      else (reject () handle ERROR message => error (message ^ Position.here position));
    val entries = map Free (take arity bindings);
    val returned = Free (nth bindings arity);
    val after = Free (nth bindings (arity + 1));
  in (ctxt, proposition, entries, returned, after) end;

fun publish bindings proposition anchor interpretation tree tree_definitions quotation_name quotation lthy =
  let
    val (_, original) = define "issy_property_original"
      (fold_rev (Term.lambda o Free) bindings (HOLogic.dest_Trueprop proposition)) lthy;
    val encoded = @{term Symbolic_Wire.encode} $ tree;
    val codec = put_simpset (simpset_of @{context}) original addsimps
      (tree_definitions @ @{thms Symbolic_Wire.module_tree_def Symbolic_Wire.wire_schema_def
        Symbolic_Wire.node_def Symbolic_Wire.number_def});
    val conversion = closed "property encoding conversion" (Simplifier.rewrite codec (Thm.cterm_of original encoded));
    val literal = Thm.term_of (Thm.rhs_of conversion);
    fun byte (Const (@{const_name Suc}, _) $ value) =
          let val number = byte value
          in if number < 255 then number + 1 else error "property byte outside U8" end
      | byte value =
          let val (typ, number) = HOLogic.dest_number value
          in if typ = HOLogic.natT andalso 0 <= number andalso number < 256 then number
            else error "property byte outside U8" end;
    val bytes = map byte (HOLogic.dest_list literal);
    val _ = if length bytes <= 262144 andalso forall (fn value => 0 <= value andalso value < 256) bytes
      then () else error "property wire byte limit";
    val exported_bytes = HOLogic.mk_list HOLogic.natT (map natural bytes);
    val ((artifact, (_, definition)), next) = define "issy_property_bytes" exported_bytes original;
    val wire_claim = HOLogic.mk_Trueprop (HOLogic.mk_conj
      (@{term Symbolic_Wire.bounded} $ tree, HOLogic.mk_eq (encoded, artifact)));
    val wire = Goal.prove next [] [] wire_claim (fn {context, ...} =>
      HEADGOAL (simp_tac (put_simpset (simpset_of codec) context addsimps [definition])));
    val wire = closed "property wire agreement"
      (Morphism.thm (Local_Theory.standard_morphism_theory next) wire);
    fun export name content = Export.export (Proof_Context.theory_of next)
      (Path.explode_binding0 name) [XML.Text content];
    fun theorem name proof = export name (YXML.string_of_body
      (Term_XML.Encode.term (Sign.consts_of (Proof_Context.theory_of next)) (Thm.full_prop_of proof)));
    val _ = export quotation_name quotation;
    val _ = export "property-bytes.txt" ("[" ^ commas (map string_of_int bytes) ^ "]");
    val _ = theorem "property-anchor.yxml" anchor;
    val _ = theorem "property-interpretation.yxml" interpretation;
    val _ = theorem "property-wire.yxml" wire;
  in next end;

fun word_embedding wordT ctxt =
  if wordT = HOLogic.unitT then Abs ("word", wordT, HOLogic.mk_number HOLogic.natT 0)
  else checked (wordT --> HOLogic.natT) (Syntax.read_term ctxt "(unat :: 32 word => nat)");

fun prepare wordT scalar arity bindings source lthy =
  let
    val (ctxt, proposition, entries, returned, after) = read_subject arity bindings source refuse lthy;
    val observed = HOLogic.mk_prod (returned, after);
    val right = observation_rhs returned after (HOLogic.dest_Trueprop proposition);
    val body = quotation entries right;
    val (candidate, interpretation) = Issy_Symbolic_Replay.observation wordT scalar ctxt entries (Done body);
    val claim = HOLogic.mk_Trueprop (HOLogic.mk_eq
      (HOLogic.dest_Trueprop proposition, HOLogic.mk_eq (observed, candidate)));
    val anchor = Goal.prove ctxt [] [] claim (fn {context, ...} =>
      HEADGOAL (simp_tac (put_simpset HOL_basic_ss context addsimps
        @{thms if_True if_False prod.inject conj_commute max_def
          Symbolic_Semantics.choose_not Symbolic_Semantics.choose_conj})));
    val anchor = closed "property anchor" (fold_rev (Thm.forall_intr o Thm.cterm_of ctxt o Free) bindings anchor);
    val _ = closed "property interpretation" interpretation;
    val root = Issy_Wire.declaration wordT
      (CellHelper (scalar, (0, map (scalar_of o fastype_of) entries, Done body)));
    val tree = construct @{const_name Symbolic_Wire.module_tree} @{typ Symbolic_Wire.tree}
      [word_embedding wordT ctxt, natural 0, HOLogic.mk_list (Issy_Wire.entryT wordT) [root]];
  in publish bindings proposition anchor interpretation tree [] "property-observation.txt" (json_observation body) lthy end;

fun check ctxt bindings proposition =
  let
    val original = Thm.term_of (Thm.rhs_of (Proof_Context.get_thm ctxt "issy_property_original_def"));
    val applied = Envir.beta_eta_contract (list_comb (original, map Free bindings));
  in if HOLogic.dest_Trueprop proposition aconv applied then ()
    else error "changed property after quotation" end;

end;
