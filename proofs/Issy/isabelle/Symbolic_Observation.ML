(* Candidate terms are checked by Symbolic_Replay before use.
   Reification and Lean/HOL correspondence remain trusted. *)
structure Issy_Symbolic =
struct

datatype scalar = Bool | U32;
datatype comparison = Equal | Unequal | Less | LessEqual | Greater | GreaterEqual;
datatype value = Literal of bool | Word of string | Parameter of int
  | Choose of value * value * value | Negation of value
  | Compare of comparison * value * value;
datatype returned = Success of value | Refusal of value
  | ResultBranch of value * returned * returned;
datatype observation = Pair of returned * value
  | Branch of value * observation * observation;
datatype 'a program = Done of 'a | ProgramBranch of value * 'a program * 'a program
  | Call of int * value list * 'a program
  | CallCell of int * value list * 'a program * 'a program;
datatype helper = ScalarHelper of scalar * (int * scalar list * value program)
  | CellHelper of scalar * (int * scalar list * observation program);

fun scalar_type Bool = HOLogic.boolT
  | scalar_type U32 = Syntax.read_typ @{context} "32 word";
fun returned_type typ = Type (@{type_name sum}, [typ, typ]);
fun observation_type typ = HOLogic.mk_prodT (returned_type typ, typ);
fun checked typ term = if fastype_of term = typ then term else error "symbolic scalar type mismatch";

fun branch condition yes no =
  if fastype_of condition = HOLogic.boolT andalso fastype_of yes = fastype_of no
  then Const (@{const_name If}, HOLogic.boolT --> fastype_of yes -->
    fastype_of yes --> fastype_of yes) $ condition $ yes $ no
  else error "ill-typed symbolic branch";

fun value entries (Literal literal) = if literal then @{term True} else @{term False}
  | value entries (Word digits) =
      (case Int.fromString digits of
        SOME number => if size digits <= 10 andalso forall Char.isDigit (String.explode digits)
          andalso number >= 0 andalso number < 4294967296
          then HOLogic.mk_number (scalar_type U32) number else error "invalid symbolic word"
      | NONE => error "invalid symbolic word")
  | value entries (Parameter index) =
      if index >= 0 andalso index < length entries then nth entries index
      else error "invalid symbolic parameter"
  | value entries (Choose (condition, yes, no)) =
      branch (value entries condition) (value entries yes) (value entries no)
  | value entries (Negation inner) = HOLogic.mk_not (checked HOLogic.boolT (value entries inner))
  | value entries (Compare (comparison, left, right)) =
      let
        val wordT = scalar_type U32;
        val first = checked wordT (value entries left);
        val second = checked wordT (value entries right);
        fun relation name = Const (name, wordT --> wordT --> HOLogic.boolT);
      in
        (case comparison of
          Equal => HOLogic.mk_eq (first, second)
        | Unequal => HOLogic.mk_not (HOLogic.mk_eq (first, second))
        | Less => relation @{const_name less} $ first $ second
        | LessEqual => relation @{const_name less_eq} $ first $ second
        | Greater => relation @{const_name less} $ second $ first
        | GreaterEqual => relation @{const_name less_eq} $ second $ first)
      end;

fun returned typ entries (Success term) =
      Const (@{const_name Inl}, typ --> returned_type typ) $ checked typ (value entries term)
  | returned typ entries (Refusal term) =
      Const (@{const_name Inr}, typ --> returned_type typ) $ checked typ (value entries term)
  | returned typ entries (ResultBranch (condition, yes, no)) =
      branch (value entries condition) (returned typ entries yes) (returned typ entries no);

fun observation scalar entries (Pair (result, after)) =
      let val typ = scalar_type scalar
      in HOLogic.mk_prod (returned typ entries result, checked typ (value entries after)) end
  | observation scalar entries (Branch (condition, yes, no)) =
      branch (value entries condition) (observation scalar entries yes) (observation scalar entries no);

fun summary_name identity = "issy_summary" ^ string_of_int identity;

fun program interpret ctxt entries (Done term) = interpret entries term
  | program interpret ctxt entries (ProgramBranch (condition, yes, no)) =
      branch (value entries condition) (program interpret ctxt entries yes) (program interpret ctxt entries no)
  | program interpret ctxt entries (Call (identity, arguments, next)) =
      let
        val helper = Proof_Context.read_const {proper = true, strict = true} ctxt (summary_name identity);
        val args = map (value entries) arguments;
        val resultT = body_type (fastype_of helper);
        val _ = if resultT = scalar_type Bool orelse resultT = scalar_type U32
          then () else error "unsupported scalar helper result type";
        val _ = checked (fold_rev (curry (op -->)) (map fastype_of args) resultT) helper;
        val used = fold Term.add_free_names entries [];
        val binding = Free (singleton (Name.variant_list used) "issy_call", resultT);
        val body = program interpret ctxt (binding :: entries) next;
        val abstraction = Term.lambda binding body;
      in Const (@{const_name Let}, resultT --> fastype_of abstraction --> fastype_of body)
        $ list_comb (helper, args) $ abstraction end
  | program interpret ctxt entries (CallCell (identity, arguments, yes, no)) =
      let
        val helper = Proof_Context.read_const {proper = true, strict = true} ctxt (summary_name identity);
        val args = map (value entries) arguments;
        val outputT = body_type (fastype_of helper);
        val (_, payloadT) = HOLogic.dest_prodT outputT;
        val _ = if payloadT = scalar_type Bool orelse payloadT = scalar_type U32
          then () else error "unsupported symbolic payload type";
        val _ = checked (fold_rev (curry (op -->)) (map fastype_of args) (observation_type payloadT)) helper;
        val used = fold Term.add_free_names entries [];
        val [call_name, payload_name] = Name.variant_list used ["issy_call", "issy_payload"];
        val binding = Free (call_name, outputT);
        val payload = Free (payload_name, payloadT);
        val following = payload :: HOLogic.mk_snd binding :: entries;
        val left = program interpret ctxt following yes;
        val right = program interpret ctxt following no;
        val _ = checked (fastype_of left) right;
        val resultT = fastype_of left;
        val body = Const (@{const_name case_sum},
          (payloadT --> resultT) --> (payloadT --> resultT) --> returned_type payloadT --> resultT)
          $ Term.lambda payload left $ Term.lambda payload right $ HOLogic.mk_fst binding;
        val abstraction = Term.lambda binding body;
      in Const (@{const_name Let}, outputT --> fastype_of abstraction --> resultT)
        $ list_comb (helper, args) $ abstraction end;

fun parameters types = map_index (fn (i, scalar) => Free ("p" ^ string_of_int i, scalar_type scalar)) types;

fun summary_equation ctxt (identity, types) =
  let
    val definition = Proof_Context.get_thm ctxt (summary_name identity ^ "_def");
    val entries = parameters types;
    val applied = fold (fn entry => fn theorem => Thm.combination theorem
      (Thm.reflexive (Thm.cterm_of ctxt entry))) entries definition;
  in fold_rev Logic.all entries (Envir.beta_eta_contract (Thm.prop_of applied)) end;

end;
