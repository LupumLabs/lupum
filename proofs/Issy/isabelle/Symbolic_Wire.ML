structure Issy_Wire =
struct

open Issy_Symbolic
open Issy_Symbolic_Replay

fun entryT wordT = Type (@{type_name Symbolic_Wire.entry}, [wordT]);
fun bodyT wordT = Type (@{type_name Symbolic_Wire.body}, [wordT]);

fun sort Bool = @{term Symbolic_Wire.BooleanSort}
  | sort U32 = @{term Symbolic_Wire.WordSort};

fun declaration wordT helper =
  let
    fun entry identity types body =
      construct @{const_name Symbolic_Wire.Entry} (entryT wordT)
        [HOLogic.mk_number HOLogic.natT identity,
          HOLogic.mk_list @{typ Symbolic_Wire.scalar_type} (map sort types), body];
  in
    (case helper of
      ScalarHelper (typ, (identity, types, body)) =>
        entry identity types (construct @{const_name Symbolic_Wire.ScalarBody} (bodyT wordT)
          [sort typ, reify_program wordT (reify_value wordT) (expressionT wordT) body])
    | CellHelper (typ, (identity, types, body)) =>
        entry identity types (construct @{const_name Symbolic_Wire.CellBody} (bodyT wordT)
          [sort typ, reify_program wordT (reify_observation wordT) (observationT wordT) body]))
  end;

fun define_helpers wordT helpers lthy =
  let
    val path = Path.append (Resources.master_directory (Proof_Context.theory_of lthy))
      (Path.basic "contract.bin");
    val bytes = File_Stream.open_input (File_Stream.input_size 262145) path;
    val _ = if size bytes <= 262144 then () else error "symbolic wire byte limit";
    val artifact = HOLogic.mk_list HOLogic.natT
      (map (HOLogic.mk_number HOLogic.natT o Char.ord) (String.explode bytes));
    val checked = Issy_Symbolic_Replay.define_helpers wordT helpers lthy;
    val entries = HOLogic.mk_list (entryT wordT) (rev (map (declaration wordT) helpers));
    val (_, with_helpers) = Local_Theory.define
      ((Binding.name "issy_contract_helpers", NoSyn),
        ((Binding.name "issy_contract_helpers_def", []), entries)) checked;
    val (_, next) = Local_Theory.define
      ((Binding.name "issy_contract_bytes", NoSyn),
        ((Binding.name "issy_contract_bytes_def", []), artifact)) with_helpers;
  in next end;

fun observation wordT scalar ctxt entries body =
  let
    val (summary, interpretation) = Issy_Symbolic_Replay.observation wordT scalar ctxt entries body;
    val root = declaration wordT (CellHelper (scalar, (0, map (scalar_of o fastype_of) entries, body)));
    val helpers = checked (HOLogic.listT (entryT wordT)) (Syntax.read_term ctxt "issy_contract_helpers");
    val definitions = HOLogic.cons_const (entryT wordT) $ root $ helpers;
    val word = if wordT = HOLogic.unitT then Abs ("word", wordT, HOLogic.mk_number HOLogic.natT 0)
      else checked (wordT --> HOLogic.natT) (Syntax.read_term ctxt "(unat :: 32 word => nat)");
    val tree = construct @{const_name Symbolic_Wire.module_tree} @{typ Symbolic_Wire.tree}
      [word, HOLogic.mk_number HOLogic.natT 0, definitions];
    val artifact = checked (HOLogic.listT HOLogic.natT) (Syntax.read_term ctxt "issy_contract_bytes");
    val bounded = @{term Symbolic_Wire.bounded} $ tree;
    val encoded = @{term Symbolic_Wire.encode} $ tree;
    val proposition = HOLogic.mk_Trueprop (HOLogic.mk_conj
      (bounded, HOLogic.mk_eq (encoded, artifact)));
    val equation = Goal.prove ctxt [] [] proposition (fn {context, ...} =>
      HEADGOAL (simp_tac (context addsimps
        (@{thms Symbolic_Wire.module_tree_def Symbolic_Wire.wire_schema_def Symbolic_Wire.node_def
            Symbolic_Wire.number_def}
          @ [Proof_Context.get_thm ctxt "issy_contract_helpers_def",
             Proof_Context.get_thm ctxt "issy_contract_bytes_def"]))))
      handle ERROR message => refuse message;
    val claim = Thm.full_prop_of equation;
    val _ = if Thm.nprems_of equation = 0 andalso null (Thm.hyps_of equation)
      andalso null (Term.add_frees claim []) andalso null (Term.add_vars claim [])
      andalso null (Term.add_tfrees claim []) andalso null (Term.add_tvars claim [])
      andalso not (Thm_Deps.has_skip_proof [equation]) then ()
      else error "unfinished symbolic wire agreement";
  in (summary, interpretation, equation) end;

end;
