# frozen_string_literal: true

require_relative "helper"

class TestText < Minitest::Test
  include Helper

  Text = Rhapsode::Text

  def text(station = 1, document: 9, **options)
    Text.new(document, exclusive_station: station, **options)
  end

  # Replaces bytes of a text frame and seals it again.
  def forge(frame, edits)
    payload = frame.byteslice(0...-4)
    edits.each { |offset, byte| payload.setbyte(offset, byte) }
    payload + [Zlib.crc32(payload)].pack("N")
  end

  def test_offsets_count_scalars_and_refused_edits_change_nothing
    doc = text((1 << 32) - 1, document: (1 << 128) - 1)
    assert_empty doc
    doc.insert(0, "🐺\0e\u0301")
    assert_equal 4, doc.length
    assert_equal doc.length, doc.text.length
    doc.replace(1, 2, "☕")
    assert_equal "🐺☕e\u0301", doc.to_s
    assert_equal Encoding::UTF_8, doc.text.encoding
    before = doc.snapshot
    refuse("INVALID_RANGE", start: 3, end: 2, length: 4) { doc.delete(3, 2) }
    error = refuse("INVALID_RANGE", start: 0, end: 5, limit: nil, station: nil) { doc.delete(0, 5) }
    assert_equal "invalid scalar range 0..5 for text of length 4", error.message
    assert_equal before, doc.snapshot
    assert_equal (1 << 128) - 1, Text.restore(before, exclusive_station: 0).document
  end

  def test_concurrent_insertion_survives_removal_and_duplicate_delivery
    alice = text(1)
    alice.insert(0, "ab")
    original = alice.snapshot
    bob = Text.restore(original, exclusive_station: 2)
    alice.delete(0, 2)
    Thread.new { bob.insert(1, "c") }.join
    a, b = alice.snapshot, bob.snapshot
    [b, b].each { |frame| assert_nil alice.receive(frame) }
    [a, original].each { |frame| bob.receive(frame) }
    assert_equal "c", alice.text
    assert_equal alice.snapshot, bob.snapshot
  end

  def test_a_claim_repairs_a_lost_edit
    ada, bea = text(1), text(2)
    ada.insert(0, "ab") # never delivered
    late = ada.delete(0, 1)
    before = bea.snapshot
    refuse("PREMATURE", station: 1, counter: 1) { bea.receive(late) }
    assert_equal before, bea.snapshot
    bea.receive(ada.changes_since(bea.claim))
    bea.receive(late)
    assert_equal "b", bea.text
    assert_equal ada.snapshot, bea.snapshot
  end

  def test_deleted_positions_still_charge_capacity
    doc = text(0, max_retained: 1)
    doc.insert(0, "x")
    doc.delete(0, 1)
    before = doc.snapshot
    peer = text(1)
    peer.insert(0, "y")
    refuse("CAPACITY", limit: 1, required: 2) { doc.receive(peer.snapshot) }
    refuse("CAPACITY", limit: 1, required: 2) { doc.insert(0, "z") }
    refuse("CAPACITY", limit: 0, required: 1) { Text.restore(before, exclusive_station: 2, max_retained: 0) }
    assert_equal before, doc.snapshot
    recovered = Text.restore(before, exclusive_station: 2, max_retained: 2)
    recovered.receive(peer.snapshot)
    assert_equal "y", recovered.text
  end

  def test_receive_checks_authority_and_frame_before_mutation
    doc, peer = text(0), text(0)
    before = doc.snapshot
    peer.insert(0, "x")
    frame = peer.snapshot
    refuse("WRITER_AHEAD", station: 0, held: 0, incoming: 1) { doc.receive(frame) }
    refuse("DOCUMENT_MISMATCH") { doc.receive(text(1, document: 8).snapshot) }
    refuse("WIRE") { doc.receive(frame.byteslice(1..)) }
    refuse("CHECKSUM_MISMATCH") { doc.receive(flip(frame)) }
    assert_equal before, doc.snapshot
  end

  def test_claims_and_changes_are_distinct_checked_frames
    doc, small = text(1), text(2, max_retained: 0)
    change, claim = doc.insert(0, "x"), doc.claim
    before = doc.snapshot
    [
      [doc, :receive, claim, "WIRE"],
      [doc, :changes_since, change, "WIRE"],
      [doc, :changes_since, before, "WIRE"],
      [doc, :changes_since, text(1, document: 8).claim, "DOCUMENT_MISMATCH"],
      [doc, :changes_since, flip(claim), "CHECKSUM_MISMATCH"],
      [doc, :receive, flip(change), "CHECKSUM_MISMATCH"],
      [small, :changes_since, claim, "CAPACITY"],
      [small, :receive, change, "CAPACITY"]
    ].each { |replica, call, frame, code| refuse(code) { replica.public_send(call, frame) } }
    assert_equal before, doc.snapshot
  end

  def test_structural_refusals_keep_their_codes
    doc = text(1)
    doc.insert(0, "ab")
    pair = doc.snapshot
    gone = text(1)
    gone.insert(0, "a")
    gone.delete(0, 1)
    # Offsets into the sequence and the character rows of these exact snapshots.
    [
      [pair, { 53 => 1 }, "UNPLACED"],
      [pair, { 67 => 1 }, "INVALID_RANK"],
      [pair, { 105 => 1 }, "UNEXPECTED_CHARACTER"],
      [pair, { 130 => 1 }, "MISSING_CHARACTER"],
      [pair, { 28 => 0xff }, "WIRE"],
      [gone.snapshot, { 48 => 2 }, "HISTORY_GAP"]
    ].each do |frame, edits, code|
      refuse(code) { Text.restore(forge(frame, edits), exclusive_station: 9) }
    end
    refuse("HISTORY_GAP", station: 1) do
      Text.restore(forge(gone.snapshot, { 48 => 2 }), exclusive_station: 9)
    end
    forged = forge(pair, { pair.bytesize - 5 => "z".ord })
    refuse("BINDING_CONFLICT") { Text.restore(pair, exclusive_station: 9).receive(forged) }
  end

  def test_arguments_are_never_coerced
    called = []
    sly = Class.new.new
    %i[to_int to_i to_str to_s name inspect].each do |name|
      [sly, sly.class].each { |target| target.define_singleton_method(name) { called << name } }
    end
    doc = text(1)
    [nil, 0.0, "0", sly].each do |wrong|
      assert_raises(TypeError) { Text.new(wrong, exclusive_station: 1) }
      assert_raises(TypeError) { Text.new(1, exclusive_station: wrong) }
      assert_raises(TypeError) { Text.new(1, exclusive_station: 1, max_retained: wrong) }
      assert_raises(TypeError) { doc.insert(wrong, "x") }
    end
    [nil, :x, 1, ["x"], sly].each do |wrong|
      assert_raises(TypeError) { doc.insert(0, wrong) }
      assert_raises(TypeError) { doc.receive(wrong) }
      assert_raises(TypeError) { doc.changes_since(wrong) }
      assert_raises(TypeError) { Text.restore(wrong, exclusive_station: 1) }
    end
    assert_empty called
    [-1, 1 << 128].each { |id| assert_raises(RangeError) { Text.new(id, exclusive_station: 1) } }
    [-1, 1 << 32].each { |id| assert_raises(RangeError) { Text.new(1, exclusive_station: id) } }
    assert_raises(RangeError) { Text.new(1, exclusive_station: 1, max_retained: 1_000_001) }
    assert_raises(RangeError) { doc.insert(-1, "x") }
    assert_raises(ArgumentError) { doc.insert(0, "a" * 1_000_001) }
    # The limit counts characters in every encoding, byte order mark or not.
    %w[UTF-32 UTF-16 ISO-2022-JP].each do |encoding|
      small = Text.new(1, exclusive_station: 1, max_retained: 1)
      refuse("CAPACITY") { small.insert(0, ("aあ" * 500_000).encode(encoding)) }
      assert_raises(ArgumentError) { small.insert(0, ("aあ" * 500_000 + "a").encode(encoding)) }
    end
    widest = ("한".unicode_normalize(:nfd) * 1_000_000).force_encoding("UTF8-MAC")
    refuse("CAPACITY") { Text.new(1, exclusive_station: 1, max_retained: 1).insert(0, widest) }
    # Redundant escapes can spend any number of bytes on one character.
    escapes = ("\e(B" * 3_000_000 + "x").force_encoding("ISO-2022-JP")
    error = assert_raises(ArgumentError) { doc.insert(0, escapes) }
    assert_match(/9000000 bytes/, error.message)
    assert_raises(ArgumentError) { doc.changes_since("\0" * 28_000_037) }
    assert_raises(ArgumentError) { Text.new(1) }
    assert_raises(ArgumentError) { Text.new(1, exclusive_station: 1, retained: 1) }
    assert_raises(ArgumentError) { Text.new(1, { exclusive_station: 1 }) }
    assert_empty doc
  end

  def test_text_is_transcoded_and_invalid_bytes_are_refused
    doc = text(1)
    doc.insert(0, "é".encode("ISO-8859-1"))
    doc.insert(1, "🐺".encode("UTF-16LE"))
    doc.insert(2, "!".b)
    assert_equal "é🐺!", doc.text
    before = doc.snapshot
    ["\xff", "\xed\xa0\x80", "é".b].each do |wrong|
      assert_raises(EncodingError) { doc.insert(0, wrong) }
    end
    assert_equal before, doc.snapshot
  end

  def test_golden_frames_match_every_binding
    document = 0x000102030405060708090a0b0c0d0e0f
    ada, bea = text(0x10111213, document:), text(7, document:)
    frames = { "insert" => ada.insert(0, "a🐺") }
    bea.receive(frames["insert"])
    frames["replace"] = ada.replace(1, 2, "e\u0301")
    frames["concurrent"] = bea.insert(0, "☕ ")
    bea.receive(frames["replace"])
    ada.receive(frames["concurrent"])
    assert_equal "☕ ae\u0301", ada.text
    assert_equal ada.text, bea.text
    frames["claim"] = bea.claim
    frames["current"] = ada.changes_since(frames["claim"])
    frames["fresh-claim"] = text(0, document:).claim
    frames["history"] = ada.changes_since(frames["fresh-claim"])
    frames["snapshot"] = ada.snapshot
    assert_equal golden("../../tests/fixtures/text-v1.txt"), hex(frames)
    frames.each_value do |frame|
      assert_predicate frame, :frozen?
      assert_equal Encoding::BINARY, frame.encoding
    end
  end
end
