(* The retained declaration supplies inner syntax and its native positions. *)

structure Issy_Statement_Source:
sig
  val proposition: Proof.context -> string -> Input.source -> string * Position.T
end =
struct

fun proposition ctxt expected input =
  let
    fun refuse message = error (message ^ Position.here (Input.pos_of input));
    val keywords = Thy_Header.get_keywords (Proof_Context.theory_of ctxt);
    val tokens = Token.tokenize keywords {strict = true} (Input.source_explode input);
    val _ = if length tokens <= 4096 then () else refuse "Isar statement token limit";
    val proper = filter Token.is_proper tokens;
    val token = (case proper of
        [_, name, _, prop] =>
          if Token.kind_of name = Token.Ident andalso
            member (op =) [Token.String, Token.Cartouche] (Token.kind_of prop)
          then prop else refuse "unsupported Isar statement source"
      | _ => refuse "unsupported Isar statement source");
    (* Token.inner_syntax_of treats decoded YXML as trusted transport markup. *)
    val _ = if YXML.detect (Token.content_of token)
      then refuse "Isar source cannot supply internal markup" else ();
    val grammar = Parse.command --
      (Parse_Spec.statement -- Parse_Spec.if_statement -- Parse.for_fixes);
    val text = (case Scan.read Token.stopper grammar proper of
        SOME (command, (([((_, []), [(prop, [])])], []), [])) =>
          if member (op =) ["lemma", "theorem"] command then prop
          else refuse "unsupported Isar statement command"
      | _ => refuse "unsupported Isar statement source");
    val _ = if Token.content_of token = expected andalso text = Token.inner_syntax_of token
      then () else refuse "Isar proposition differs from retained source";
  in (text, Token.pos_of token) end;

end;
