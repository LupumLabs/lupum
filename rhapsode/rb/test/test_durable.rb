# frozen_string_literal: true

require_relative "helper"
require "pathname"
require "rbconfig"
require "zlib"

return if Gem.win_platform?

# Checkpoints at the Ruby boundary. test_conformance.rb covers their behaviour.
class TestDurable < Minitest::Test
  include Helper

  DurableText, Manifest, View = Rhapsode::DurableText, Rhapsode::Manifest, Rhapsode::ViewVersion
  DOCUMENT = MANIFEST.document

  def create(directory = slot, **changes, &)
    closing DurableText.create(directory, MANIFEST, **OPTIONS, **changes, &)
  end

  def reopen(directory, **changes, &)
    closing DurableText.open(directory, MANIFEST, **OPTIONS, **changes, &)
  end

  def checkpoint(directory)
    "#{directory}/checkpoint"
  end

  def test_views_and_receipts_are_values
    writer = create(Pathname(slot))
    view = writer.view_version
    assert_equal View.new(document: DOCUMENT, station: 0, revision: 0), view
    accepted = writer.insert(1, view, 0, "é")
    assert_equal Rhapsode::Receipt.new(operation: 1, station: 0, debit: 1, first_counter: 1), accepted
    # A copy of the view and the same text in another encoding ask for the same edit.
    assert_equal accepted, writer.insert(1, View.new(DOCUMENT, 0, 0), 0, "é".encode("UTF-16LE"))
    assert_equal({ accepted => 1 }, { writer.receipt(1, view.dup, 0, 0, "é") => 1 })
    assert_equal ["é", "é", Encoding::UTF_8], [writer.text, writer.to_s, writer.text.encoding]
    refute_predicate writer, :closed?
    2.times { assert_nil writer.close }
    assert_predicate writer, :closed?
  end

  def test_a_block_closes_the_writer_however_it_ends
    directory, lent = slot, []
    assert_equal :done, create(directory) { |writer| lent << writer && :done }
    assert_raises(KeyError) { reopen(directory) { |writer| lent << writer && raise(KeyError) } }
    assert_equal :thrown, catch(:out) { reopen(directory) { |w| lent << w && throw(:out, :thrown) } }
    broken = reopen(directory) do |writer|
      lent << writer
      break :broken
    end
    assert_equal :broken, broken
    reopen(directory) { |writer| lent << writer.freeze.tap(&:close) }
    assert_equal [true] * 5, lent.map(&:closed?)
  end

  def test_a_killed_process_leaves_its_last_commit
    directory = slot
    work = lambda do
      writer = create(directory)
      [writer.view_version, writer.insert(1, writer.view_version, 0, "kept")]
    end
    (view, accepted), = forked(work, killed: true)
    # A crash can also leave an unfinished replacement behind.
    File.binwrite("#{directory}/.checkpoint.tmp", "partial")
    reopen(directory) do |writer|
      assert_equal "kept", writer.text
      assert_equal accepted, writer.receipt(1, view, 0, 0, "kept")
      assert_equal accepted, writer.insert(1, view, 0, "kept")
      assert_equal 5, writer.insert(2, writer.view_version, 4, "!").first_counter
    end
    assert_equal "kept!", reopen(directory, &:text)
  end

  def test_a_lost_receipt_can_be_asked_for_again
    directory = slot
    create(directory) do |writer|
      view = writer.view_version
      [Interrupt, RuntimeError].each_with_index do |error, index|
        assert_raises(error) do
          interrupting(-> { raise error }) { writer.insert(index + 1, view, 0, "x") }
        end
        accepted = writer.receipt(index + 1, view, 0, 0, "x")
        assert_equal index + 1, accepted.first_counter
        assert_equal accepted, writer.insert(index + 1, view, 0, "x")
        view = writer.view_version
      end
      nested = nil
      inner = -> { nested = writer.insert(4, writer.view_version, 0, "z") }
      outer = interrupting(inner) { writer.insert(3, view, 0, "y") }
      assert_equal [3, 4], [outer, nested].map(&:first_counter)
      assert_equal "zyxx", writer.text
    end
  end

  # A frozen writer could never reload, so it must not be disabled.
  def test_history_from_a_newer_handle_disables_only_an_unfrozen_writer
    directory = slot
    newer = create(directory)
    view = newer.view_version
    accepted = newer.insert(1, view, 0, "a")
    frozen, *behind = Array.new(4) { reopen(directory) }
    frozen.freeze
    held = newer.claim
    newer.insert(2, newer.view_version, 1, "b")
    claim, frame, change = newer.claim, newer.snapshot, newer.changes_since(held)
    witnesses = [
      ->(writer) { writer.changes_since(claim) },
      ->(writer) { writer.receive(frame) },
      ->(writer) { writer.receive(change) }
    ]
    witnesses.each { |witness| assert_raises(FrozenError) { witness.call(frozen) } }
    assert_raises(FrozenError) { frozen.changes_since(nil) }
    assert_equal ["a", accepted], [frozen.text, frozen.receipt(1, view, 0, 0, "a")]

    witnesses.zip(behind) do |witness, writer|
      refuse("WriterBehind", station: 0, held: 1, incoming: 2) { witness.call(writer) }
      refuse("Inactive") { writer.receipt(1, view, 0, 0, "a") }
      refuse("Inactive") { writer.insert(2, writer.view_version, 0, "x") }
      writer.reload
      assert_equal ["ab", accepted], [writer.text, writer.receipt(1, view, 0, 0, "a")]
      witness.call(writer)
    end
  end

  def test_a_manifest_is_a_checked_value
    text = Rhapsode::Text.new(DOCUMENT, exclusive_station: 1)
    empty = text.snapshot
    text.insert(0, "x")
    quotas, base = { 0 => 8, 1 => 8 }, +text.snapshot
    given = { document: DOCUMENT, quotas:, operation_limit: 10, max_retained: 17 }
    held = Manifest.new(**given, base:)
    # What is given stays the caller's to change.
    quotas[2] = 8
    base.clear
    assert_equal [{ 0 => 8, 1 => 8 }, text.snapshot], [held.quotas, held.base]
    assert_equal Manifest.new(**given, quotas: held.quotas, base: text.snapshot), held
    refute_equal MANIFEST, held
    assert_equal [100_000, nil], Manifest.new(document: 1, quotas: { 0 => 1 }, operation_limit: 1).deconstruct_keys(%i[max_retained base]).values
    [
      [RangeError, { document: 1 << 128 }], [RangeError, { max_retained: 1_000_001 }],
      [RangeError, { quotas: { 1 << 32 => 0 } }], [RangeError, { quotas: { 0 => -1 } }],
      *[nil, 1, [[0, 1]], { 0 => 1.0 }, { nil => 1 }].map { |wrong| [TypeError, { quotas: wrong }] },
      [TypeError, { base: 1 }], [TypeError, { max_retained: nil }], [TypeError, { operation_limit: "1" }],
      [ArgumentError, { limit: 1 }]
    ].each { |error, changes| assert_raises(error, changes.to_s) { MANIFEST.with(**changes) } }
    [{}, (0..65_536).to_h { |station| [station, 0] }].each { |wrong| refuse("RosterSize") { MANIFEST.with(quotas: wrong) } }
    refuse("LimitExceeded", limit: 16, required: 17) { MANIFEST.with(base: text.snapshot) }
    refuse("DocumentMismatch") { MANIFEST.with(document: 1, base: empty) }
    %i[document quotas operation_limit].each { |name| assert_raises(ArgumentError) { Manifest.new(**given.except(name)) } }
  end

  # A subclass could copy what is out of bounds, or into something else.
  def test_a_manifest_copies_only_what_is_in_bounds
    copied = []
    own = Module.new { define_method(:dup) { copied << self.class } }
    hash, string = [Hash, String].map { |plain| Class.new(plain) { include own } }
    many = hash.new.merge!((0..65_536).to_h { |station| [station, 0] })
    refuse("RosterSize") { MANIFEST.with(quotas: many) }
    refuse("InvalidFormat") { MANIFEST.with(base: string.new("junk")) }
    assert_raises(ArgumentError) { MANIFEST.with(base: string.new("\0" * 42_000_036)) }
    held = MANIFEST.with(quotas: hash.new.merge!({ 1 => 8, 0 => 8 }))
    assert_equal [MANIFEST, Hash, true, []], [held, held.quotas.class, held.quotas.frozen?, copied]
  end

  def test_arguments_are_checked_before_the_directory_is_touched
    directory = slot
    %i[create open].each do |start|
      go = ->(path, manifest = MANIFEST, **changes) { DurableText.public_send(start, path, manifest, **OPTIONS, **changes) }
      [{ exclusive_station: -1 }, *[0, -1, (256 << 20) + 1].map { |bytes| { max_checkpoint_bytes: bytes } }]
        .each { |changes| assert_raises(RangeError, changes.to_s) { go.call(directory, **changes) } }
      refuse("NotEnrolled") { go.call(directory, exclusive_station: 2) }
      ["", "\0", "#{directory}\0", "a" * 4_097, "é" * 2_049].each { |path| assert_raises(ArgumentError) { go.call(path) } }
      [nil, 1, :path, [directory]].each { |path| assert_raises(TypeError) { go.call(path) } }
      [nil, MANIFEST.to_h, Manifest.allocate].each { |wrong| assert_raises(TypeError) { go.call(directory, wrong) } }
      assert_raises(ArgumentError) { go.call(directory, quotas: {}) }
      OPTIONS.each_key do |name|
        assert_raises(ArgumentError) { DurableText.public_send(start, directory, MANIFEST, **OPTIONS.except(name)) }
      end
    end
    assert_empty Dir.children(directory)
  end

  def test_only_a_path_is_converted
    called, directory = [], slot
    path = Struct.new(:to_path) { define_method(:to_str) { called << :to_str && to_path } }
    create(path.new(directory)).close
    [nil, 1, path.new(directory)].each do |wrong|
      assert_raises(TypeError) { reopen(path.new(wrong)) }
    end
    assert_raises(TypeError) { reopen(Struct.new(:to_str).new(directory)) }
    assert_empty called
  end

  # As for `File.open`, so that a path checked before is the path opened.
  def test_a_string_is_its_own_path
    named, other = slot, slot
    path = Class.new(String) { define_method(:to_path) { other } }.new(named)
    assert_equal File.realpath(named), File.open(path) { |file| File.realpath(file.path) }
    create(path).close
    assert_equal [true, []], [File.file?(checkpoint(named)), Dir.children(other)]
  end

  def test_edit_arguments_are_checked
    writer = create
    view = writer.view_version
    [0, -1, 1 << 32].each { |id| assert_raises(RangeError) { writer.insert(id, view, 0, "a") } }
    [nil, 1.0, "1"].each { |id| assert_raises(TypeError) { writer.receipt(id, view, 0, 0, "a") } }
    [nil, [DOCUMENT, 0, 0], view.to_h, Rhapsode::CollectionLimits.new].each do |wrong|
      assert_raises(TypeError) { writer.insert(1, wrong, 0, "a") }
    end
    assert_raises(TypeError) { writer.insert(1, View.allocate, 0, "a") }
    assert_raises(RangeError) { writer.delete(1, view, -1, 0) }
    assert_raises(EncodingError) { writer.insert(1, view, 0, "\xff") }
    assert_raises(TypeError) { writer.insert(1, view, 0, :a) }
    long = "a" * 1_000_001
    assert_raises(ArgumentError) { writer.replace(1, view, 0, 0, long) }
    assert_raises(ArgumentError) { writer.receipt(1, view, 0, 0, long) }
    assert_raises(ArgumentError) { writer.changes_since("\0" * 28_000_036) }
    assert_equal [view, ""], [writer.view_version, writer.text]
    # A view is refused where it is written.
    [{ document: 1 << 128 }, { station: 1 << 32 }, { revision: 1 << 64 }, { revision: -1 }].each do |changes|
      assert_raises(RangeError) { view.with(**changes) }
    end
    assert_raises(TypeError) { view.with(revision: "0") }
    assert_raises(ArgumentError) { View.new(document: 1, station: 0) }
  end

  def test_errors_name_neither_paths_nor_text
    directory = slot
    redacted = lambda do |code, &call|
      error = refuse(code, &call)
      refute_match(/private/, error.message)
      assert_nil error.cause
    end
    redacted.call("OpenFailed") { reopen("#{directory}/private") }
    writer = create(directory)
    view = writer.view_version
    bounded = reopen(directory, max_checkpoint_bytes: File.size(checkpoint(directory)))
    redacted.call("OutcomeUnknown") { bounded.insert(1, view, 0, "private") }
    writer.reload # The next commit writes the checkpoint whole, under one checksum.
    writer.insert(1, view, 0, "private")
    redacted.call("OperationReused") { writer.insert(1, view, 0, "private2") }
    whole = File.binread(checkpoint(directory))
    other = whole.byteslice(0...-4).sub("private", "Private")
    { "ChecksumMismatch" => whole.byteslice(0...-1) + (whole.getbyte(-1) ^ 1).chr,
      "InvalidFormat" => whole.byteslice(1..),
      "InconsistentHistory" => other + [Zlib.crc32(other)].pack("N") }.each do |code, damaged|
      File.binwrite(checkpoint(directory), damaged)
      redacted.call(code) { reopen(directory) }
      redacted.call(code) { writer.reload }
    end
    # The store names the file in these two failures. Its message is not passed on.
    [["checkpoint", "LoadFailed", -> { writer.reload }], [".lock", "OpenFailed", -> { reopen(directory) }]]
      .each do |file, code, call|
      File.unlink("#{directory}/#{file}")
      File.symlink("elsewhere", "#{directory}/#{file}")
      redacted.call(code, &call)
    end
  end
end
