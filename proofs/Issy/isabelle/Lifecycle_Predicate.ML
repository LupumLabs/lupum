(* Lifecycle outcome claims are read, anchored, interpreted and encoded before any Lean proof.
   HOL proves no property of the generated function here. *)
structure Issy_Lifecycle_Predicate =
struct

datatype kind = BoolKind | WordKind | SlotKind | OptionKind | DecisionKind;
datatype value = Literal of bool | Word of int | Parameter of int
  | Choose of value * value * value | SlotOf of int * value | SlotExhausted
  | OptionNone | OptionSome of value | DecisionOf of int | Equal of kind * value * value;
datatype claim = Returns of value | Both of claim * claim | Guard of value * claim;

val refusal_message =
  "Lean lifecycle outcome reconstruction requires returned Decision equations, conjunctions and entry guards";
fun refuse () = error refusal_message;

val wordT = @{typ "32 word"};
val slotT = @{typ Lifecycle_Predicate.Slot};
val optionT = Type (@{type_name option}, [wordT]);
val decisionT = @{typ Lifecycle_Predicate.Decision};
fun kind_type BoolKind = HOLogic.boolT
  | kind_type WordKind = wordT
  | kind_type SlotKind = slotT
  | kind_type OptionKind = optionT
  | kind_type DecisionKind = decisionT;

(* Variant indices follow the Rust declaration order. *)
val slots = [@{const_name Lifecycle_Predicate.Slot.Free}, @{const_name Lifecycle_Predicate.Slot.Active},
  @{const_name Lifecycle_Predicate.Slot.Retiring}];
val slot_names = ["Free", "Active", "Retiring"];
val decisions = [@{const_name Lifecycle_Predicate.Decision.Stale},
  @{const_name Lifecycle_Predicate.Decision.NeedsOwner}, @{const_name Lifecycle_Predicate.Decision.Ready}];
val decision_names = ["Stale", "NeedsOwner", "Ready"];
fun variant names name = find_index (fn candidate => candidate = name) names;

fun quotation entries returned admit subject =
  let
    fun parameter kind term =
      let val index = find_index (fn entry => entry aconv term) entries
      in if index >= 0 andalso fastype_of term = kind_type kind then Parameter index else refuse () end;
    fun word depth term =
      (admit depth;
       case term of
         Free _ => parameter WordKind term
       | _ =>
           (case try HOLogic.dest_number term of
             SOME (typ, number) =>
               if typ = wordT andalso 0 <= number andalso number < 4294967296 then Word number else refuse ()
           | NONE => refuse ()));
    fun slot depth term =
      (admit depth;
       case term of
         Free _ => parameter SlotKind term
       | Const (name, _) =>
           if name = @{const_name Lifecycle_Predicate.Slot.Exhausted} then SlotExhausted else refuse ()
       | Const (name, _) $ payload =>
           let val index = variant slots name
           in if index >= 0 then SlotOf (index, word (depth + 1) payload) else refuse () end
       | _ => refuse ());
    fun option depth term =
      (admit depth;
       case term of
         Free _ => parameter OptionKind term
       | Const (@{const_name None}, _) => OptionNone
       | Const (@{const_name Some}, _) $ payload => OptionSome (word (depth + 1) payload)
       | _ => refuse ());
    fun guard depth term =
      (admit depth;
       case term of
         Const (@{const_name True}, _) => Literal true
       | Const (@{const_name False}, _) => Literal false
       | Const (@{const_name Not}, _) $ inner =>
           Choose (guard (depth + 1) inner, Literal false, Literal true)
       | Const (@{const_name conj}, _) $ left $ right =>
           Choose (guard (depth + 1) left, guard (depth + 1) right, Literal false)
       | Const (@{const_name HOL.eq}, Type (_, [operand, _])) $ left $ right =>
           if operand = slotT then Equal (SlotKind, slot (depth + 1) left, slot (depth + 1) right)
           else if operand = optionT then Equal (OptionKind, option (depth + 1) left, option (depth + 1) right)
           else refuse ()
       | Free _ => parameter BoolKind term
       | _ => refuse ());
    fun decision depth term =
      (admit depth;
       case term of
         Const (@{const_name If}, _) $ condition $ yes $ no =>
           Choose (guard (depth + 1) condition, decision (depth + 1) yes, decision (depth + 1) no)
       | Const (name, _) =>
           let val index = variant decisions name
           in if index >= 0 then DecisionOf index else refuse () end
       | _ => refuse ());
    fun claim depth term =
      (admit depth;
       case term of
         Const (@{const_name conj}, _) $ left $ right => Both (claim (depth + 1) left, claim (depth + 1) right)
       | Const (@{const_name implies}, _) $ condition $ body =>
           Guard (guard (depth + 1) condition, claim (depth + 1) body)
       | Const (@{const_name HOL.eq}, _) $ left $ right =>
           if left aconv returned then Returns (decision (depth + 1) right) else refuse ()
       | _ => refuse ());
  in claim 0 subject end;

fun checked typ term = if fastype_of term = typ then term else error "lifecycle outcome type mismatch";

fun value entries (Literal flag) = if flag then @{term True} else @{term False}
  | value entries (Word number) = HOLogic.mk_number wordT number
  | value entries (Parameter index) = nth entries index
  | value entries (Choose (condition, yes, no)) =
      let val left = value entries yes
      in Const (@{const_name If}, HOLogic.boolT --> fastype_of left --> fastype_of left --> fastype_of left)
        $ checked HOLogic.boolT (value entries condition) $ left $ checked (fastype_of left) (value entries no) end
  | value entries (SlotOf (index, payload)) =
      Const (nth slots index, wordT --> slotT) $ checked wordT (value entries payload)
  | value entries SlotExhausted = Const (@{const_name Lifecycle_Predicate.Slot.Exhausted}, slotT)
  | value entries OptionNone = Const (@{const_name None}, optionT)
  | value entries (OptionSome payload) = Const (@{const_name Some}, wordT --> optionT) $ checked wordT (value entries payload)
  | value entries (DecisionOf index) = Const (nth decisions index, decisionT)
  | value entries (Equal (kind, left, right)) =
      HOLogic.mk_eq (checked (kind_type kind) (value entries left), checked (kind_type kind) (value entries right));

fun proposition entries returned (Returns expected) =
      HOLogic.mk_eq (returned, checked decisionT (value entries expected))
  | proposition entries returned (Both (left, right)) =
      HOLogic.mk_conj (proposition entries returned left, proposition entries returned right)
  | proposition entries returned (Guard (condition, claim)) =
      HOLogic.mk_imp (checked HOLogic.boolT (value entries condition), proposition entries returned claim);

val construct = Issy_Symbolic_Replay.construct;
val natural = Issy_Symbolic_Replay.natural;
val kindT = @{typ Lifecycle_Predicate.kind};
val valueT = @{typ Lifecycle_Predicate.raw_value};
val termT = @{typ Lifecycle_Predicate.raw_term};
val claimT = @{typ Lifecycle_Predicate.raw_claim};

fun reify_kind BoolKind = @{term Lifecycle_Predicate.BoolKind}
  | reify_kind WordKind = @{term Lifecycle_Predicate.WordKind}
  | reify_kind SlotKind = @{term Lifecycle_Predicate.SlotKind}
  | reify_kind OptionKind = @{term Lifecycle_Predicate.OptionKind}
  | reify_kind DecisionKind = @{term Lifecycle_Predicate.DecisionKind};

fun reify (Literal flag) =
      construct @{const_name Lifecycle_Predicate.Literal} termT [if flag then @{term True} else @{term False}]
  | reify (Word number) = construct @{const_name Lifecycle_Predicate.Constant} termT [HOLogic.mk_number wordT number]
  | reify (Parameter index) = construct @{const_name Lifecycle_Predicate.Parameter} termT [natural index]
  | reify (Choose (condition, yes, no)) =
      construct @{const_name Lifecycle_Predicate.Choose} termT (map reify [condition, yes, no])
  | reify (SlotOf (index, payload)) =
      construct @{const_name Lifecycle_Predicate.SlotOf} termT [natural index, reify payload]
  | reify SlotExhausted = Const (@{const_name Lifecycle_Predicate.SlotExhausted}, termT)
  | reify OptionNone = Const (@{const_name Lifecycle_Predicate.OptionNone}, termT)
  | reify (OptionSome payload) = construct @{const_name Lifecycle_Predicate.OptionSome} termT [reify payload]
  | reify (DecisionOf index) = construct @{const_name Lifecycle_Predicate.DecisionOf} termT [natural index]
  | reify (Equal (kind, left, right)) =
      construct @{const_name Lifecycle_Predicate.Equal} termT [reify_kind kind, reify left, reify right];

fun reify_claim (Returns expected) = construct @{const_name Lifecycle_Predicate.Returns} claimT [reify expected]
  | reify_claim (Both (left, right)) =
      construct @{const_name Lifecycle_Predicate.Both} claimT [reify_claim left, reify_claim right]
  | reify_claim (Guard (condition, claim)) =
      construct @{const_name Lifecycle_Predicate.Guard} claimT [reify condition, reify_claim claim];

fun embed kind term =
  let
    val name = (case kind of
        BoolKind => @{const_name Lifecycle_Predicate.BoolValue}
      | WordKind => @{const_name Lifecycle_Predicate.WordValue}
      | SlotKind => @{const_name Lifecycle_Predicate.SlotValue}
      | OptionKind => @{const_name Lifecycle_Predicate.OptionValue}
      | DecisionKind => @{const_name Lifecycle_Predicate.DecisionValue});
  in construct name valueT [checked (kind_type kind) term] end;

fun node tag arguments = "[" ^ commas (quote tag :: arguments) ^ "]";
fun json_kind SlotKind = quote "slot"
  | json_kind OptionKind = quote "option"
  | json_kind _ = error "unsupported lifecycle equality kind";
fun json (Literal flag) = node "lit" [if flag then "true" else "false"]
  | json (Word number) = node "word" [string_of_int number]
  | json (Parameter index) = node "param" [string_of_int index]
  | json (Choose (condition, yes, no)) = node "if" (map json [condition, yes, no])
  | json (SlotOf (index, payload)) = node "slot" [quote (nth slot_names index), json payload]
  | json SlotExhausted = node "slot" [quote "Exhausted"]
  | json OptionNone = node "none" []
  | json (OptionSome payload) = node "some" [json payload]
  | json (DecisionOf index) = node "decision" [quote (nth decision_names index)]
  | json (Equal (kind, left, right)) = node "eq" [json_kind kind, json left, json right];
fun json_claim (Returns expected) = node "returned" [json expected]
  | json_claim (Both (left, right)) = node "both" [json_claim left, json_claim right]
  | json_claim (Guard (condition, claim)) = node "guard" [json condition, json_claim claim];

(* The last binding is `returned`; every other binding is an entry observation. *)
fun prepare bindings source lthy =
  let
    val _ = if length bindings >= 2 andalso length bindings <= 9
      andalso snd (List.last bindings) = DecisionKind
      andalso forall (fn (_, kind) => kind <> DecisionKind) (split_last bindings |> fst)
      then () else error "invalid lifecycle outcome bindings";
    val typed = map (apsnd kind_type) bindings;
    val (fixed, ctxt) = Proof_Context.add_fixes
      (map (fn (name, typ) => (Binding.name name, SOME typ, NoSyn)) typed) lthy;
    val _ = if fixed = map fst typed then () else error "lifecycle outcome names were renamed";
    val original = Syntax.read_prop ctxt source;
    val _ = if forall (member (op =) typed) (Term.add_frees original [])
      andalso null (Term.add_vars original []) andalso null (Term.add_tvars original [])
      andalso null (Term.add_tfrees original []) then () else refuse ();
    val (entry_bindings, returned_binding) = split_last typed;
    val entries = map Free entry_bindings;
    val returned = Free returned_binding;
    val kinds = map snd (fst (split_last bindings));
    val body = quotation entries returned (Issy_Property.budget ()) (HOLogic.dest_Trueprop original);
    val candidate = proposition entries returned body;
    fun close label theorem =
      Issy_Property.closed label (fold_rev (Thm.forall_intr o Thm.cterm_of ctxt o Free) typed theorem);
    val anchor = close "outcome anchor" (Goal.prove ctxt [] []
      (HOLogic.mk_Trueprop (HOLogic.mk_eq (HOLogic.dest_Trueprop original, candidate)))
      (fn {context, ...} => HEADGOAL (simp_tac context)));
    val inputs = HOLogic.mk_list valueT (map2 embed kinds entries);
    val interpreted = construct @{const_name Lifecycle_Predicate.eval_claim}
      (Issy_Symbolic_Replay.optionT HOLogic.boolT) [inputs, embed DecisionKind returned, reify_claim body];
    val interpretation = close "outcome interpretation" (Goal.prove ctxt [] []
      (HOLogic.mk_Trueprop (HOLogic.mk_eq (interpreted, Issy_Symbolic_Replay.some candidate)))
      (fn {context, ...} => Clasimp.auto_tac (context addsimps
        @{thms Lifecycle_Predicate.slot_of_def Lifecycle_Predicate.decision_of_def})));
    val tree = construct @{const_name Lifecycle_Predicate.contract_tree} @{typ Symbolic_Wire.tree}
      [HOLogic.mk_list kindT (map reify_kind kinds), reify_claim body];
  in
    Issy_Property.publish typed original anchor interpretation tree
      @{thms Lifecycle_Predicate.contract_tree_def} "property-outcome.txt" (json_claim body) lthy
  end;

end;
