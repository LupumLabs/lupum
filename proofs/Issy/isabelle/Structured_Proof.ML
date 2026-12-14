(* Native Isar proofs in a fixed context with one discharged execution premise. *)

structure Issy_Isar_Proof:
sig
  val prove: Proof.context -> term -> term -> Input.source -> thm
end =
struct

val commands =
  ["proof", "qed", "by", "have", "show", "from", "with", "then", "using",
   "unfolding", "note", "let", "fix", "assume", "next", "case", "{", "}"];
val methods = ["-", "assumption", "auto", "cases", "rule", "simp", "simp_all"];

fun refuse position message = error (message ^ Position.here position);

fun admit_method depth position text =
  if depth > 32 then refuse position "Isar method nesting limit"
  else
    (case text of
      Method.Source src =>
        if member (op =) methods (#1 (Token.name_of_src src)) then ()
        else refuse (#2 (Token.name_of_src src)) "unsupported Isar proof method"
    | Method.Combinator (_, combinator, texts) =>
        (case combinator of
          Method.Repeat1 => refuse position "unsupported Isar method repetition"
        | Method.Select_Goals _ => refuse position "unsupported Isar goal selection"
        | _ => List.app (admit_method (depth + 1) position) texts)
    | Method.Basic _ => refuse position "unsupported Isar method closure");

fun admit_token token =
  if YXML.detect (Token.content_of token)
  then refuse (Token.pos_of token) "Isar source cannot supply internal markup"
  else (case Token.kind_of token of
    Token.Control _ => refuse (Token.pos_of token) "Isar control antiquotations are not admitted"
  | Token.Error _ => refuse (Token.pos_of token) "invalid Isar proof token"
  | Token.Keyword =>
      if member (op =) ["[", "]"] (Token.content_of token)
      then refuse (Token.pos_of token) "Isar proof attributes are not admitted" else ()
  | _ =>
      if Token.is_formal_comment token then refuse (Token.pos_of token) "formal proof comments are not admitted"
      else ());

(* Bound parser recursion even when parentheses disappear from Method.text. *)
fun admit_group token depth =
  if Token.kind_of token <> Token.Keyword then depth
  else
    (case Token.content_of token of
      "(" => if depth >= 8 then refuse (Token.pos_of token) "Isar proof grouping limit" else depth + 1
    | ")" => Int.max (0, depth - 1)
    | _ => depth);

fun span_position span =
  (case Command_Span.content span of [] => Position.none | token :: _ => Token.pos_of token);

fun admit_span span =
  (case Command_Span.kind span of
    Command_Span.Ignored_Span => ()
  | Command_Span.Malformed_Span => refuse (span_position span) "malformed Isar proof command"
  | Command_Span.Command_Span (name, position) =>
      let
        val _ = if member (op =) commands name then () else refuse position "unsupported Isar proof command";
        val arguments = tl (filter Token.is_proper (Command_Span.content span));
        fun read parser =
          (case Scan.read Token.stopper parser arguments of
            SOME result => result
          | NONE => refuse position "invalid Isar method syntax");
        val texts =
          if name = "by" then
            let val (first, second) = read (Method.parse -- Scan.option Method.parse)
            in first :: the_list second end
          else if name = "proof" orelse name = "qed"
          then the_list (read (Scan.option Method.parse))
          else [];
      in List.app (fn (text, (pos, _)) => admit_method 0 pos text) texts end);

fun transitions thy input =
  let
    val source = Input.text_of input;
    val position = Input.pos_of input;
    val _ = if size source <= 16384 then () else refuse position "Isar proof source limit";
    val tokens = Token.explode (Thy_Header.get_keywords thy) position source;
    val _ = if length tokens <= 4096 then () else refuse position "Isar proof token limit";
    val _ = List.app admit_token tokens;
    val _ = fold admit_group tokens 0;
    val spans = Outer_Syntax.parse_spans tokens;
    val _ = if length spans <= 128 then () else refuse position "Isar proof command limit";
    val _ = List.app admit_span spans;
  in
    filter_out Toplevel.is_ignored (Outer_Syntax.parse_text thy (K thy) position source)
  end;

fun prove ctxt premise proposition input =
  let
    val thy = Proof_Context.theory_of ctxt;
    (* Validate every command and method before executing any proof transition. *)
    val steps = transitions thy input;
    val ([execution], assumed) = Assumption.add_assumes [Thm.cterm_of ctxt premise] ctxt;
    val (_, assumed) = Proof_Context.note_thms ""
      ((Binding.name "execution", []), [([execution], [])]) assumed;
    val result = Unsynchronized.ref (NONE: thm option);
    fun finish [[th]] context =
          (case !result of
            NONE => (result := SOME th; context)
          | SOME _ => error "multiple Isar proof results")
      | finish _ _ = error "unexpected Isar proof results";
    val initial = Toplevel.make_state (SOME thy)
      |> Toplevel.command_exception false
        (Toplevel.theory_to_proof
          (fn _ => Proof.theorem NONE finish [[(proposition, [])]] assumed) Toplevel.empty);
    fun advance transition state =
      if Toplevel.is_proof state andalso not (Toplevel.is_skipped_proof state)
      then Toplevel.command_exception false transition state
      else refuse (Toplevel.pos_of transition) "Isar commands follow a completed proof";
    val final = fold advance steps initial;
    val _ = if Toplevel.is_theory final then () else refuse (#2 (Input.range_of input)) "unfinished structured Isar proof";
    val proved = (case !result of SOME th => th | NONE => error "missing Isar proof result");
    val [exported] = Proof_Context.export assumed ctxt [proved];
    val _ = if null (Thm.hyps_of exported) andalso Thm.prems_of exported = [premise]
      andalso Thm.concl_of exported aconv proposition
      andalso not (Thm_Deps.has_skip_proof [exported]) then ()
      else error "Isar proof changed its obligation or retained assumptions";
  in exported end;

end;
