(* Native diagnostic positions, projected to bytes in the retained Isar source. *)

structure Issy_Source_Positions:
sig
  val record: Path.T -> string -> string -> exn -> unit
end =
struct

fun record output file source exn =
  let
    fun advance symbol offsets =
      let
        val at = hd offsets;
        val rest = String.extract (source, at, NONE);
        val width =
          if symbol = "\n" andalso String.isPrefix "\r\n" rest then 2
          else if symbol = "\n" andalso String.isPrefix "\r" rest then 1
          else if String.isPrefix symbol rest then size symbol
          else error "Isar source symbol normalization changed";
      in (at + width) :: offsets end;
    val offsets = fold advance (Symbol.explode source) [0] |> rev;
    val _ = if List.last offsets = size source then () else error "incomplete Isar source map";
    fun position props positions =
      let val pos = Position.of_properties props in
        (case Position.offset_of pos of
          NONE => positions
        | SOME start =>
            let val stop = the_default start (Position.end_offset_of pos) in
              if Position.file_of pos = SOME file andalso 1 <= start andalso start <= stop
                andalso stop <= length offsets
              then insert (op =) (nth offsets (start - 1), nth offsets (stop - 1)) positions
              else positions
            end)
      end;
    fun tree (XML.Text _) positions = positions
      | tree (XML.Elem ((_, props), body)) positions =
          fold tree body (position props positions);
    val positions = fold tree (YXML.parse_body (Runtime.exn_message exn)) [] |> rev;
    val _ = if length positions <= 128 then () else error "Isar diagnostic position limit";
    val text = cat_lines (map (fn (a, b) => Int.toString a ^ ":" ^ Int.toString b) positions);
  in File.write output text end;

end;
