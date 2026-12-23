# frozen_string_literal: true

require_relative "helper"
require "rbconfig"

class TestOwnership < Minitest::Test
  include Helper
  include Rhapsode

  OWNERS = [Text, MultiValueRegister, ObservedSet].freeze

  def owners
    OWNERS.map { |owner| owner.new(1, exclusive_station: 1) }
  end

  # Runs `during` while the next receipt is built.
  module Interruption
    singleton_class.attr_accessor :pending

    def initialize(**)
      during, Interruption.pending = Interruption.pending, nil
      during&.call
      super
    end
  end
  [ElementId, ReceiveReceipt].each { |record| record.prepend(Interruption) }

  def interrupting(during)
    Interruption.pending = during
    yield
  end

  def test_a_writer_cannot_be_copied
    owners.each do |owner|
      assert_raises(TypeError) { owner.dup }
      assert_raises(TypeError) { owner.clone }
      assert_raises(TypeError) { owner.clone(freeze: true) }
      assert_raises(TypeError) { Marshal.dump(owner) }
      name = owner.class.name
      assert_raises(TypeError) { Marshal.load("\x04\bo:#{(name.size + 5).chr}#{name}\0") }
      assert_raises(TypeError) { Class.new(owner.class) }
    end
  end

  # A fresh process, because making one owner could hide a leftover allocator.
  def test_only_constructors_make_a_writer
    script = <<~RUBY
      [Rhapsode::Text, Rhapsode::MultiValueRegister, Rhapsode::ObservedSet].each do |owner|
        owner.allocate
        abort "allocated \#{owner}"
      rescue TypeError
        next
      end
    RUBY
    paths = $LOAD_PATH.map { |path| "-I#{path}" }
    assert system(RbConfig.ruby, *paths, "-rrhapsode", "-e", script)
  end

  def test_frozen_writers_only_read
    text, register, set = owners.each(&:freeze)
    edits = [
      -> { text.insert(0, "x") }, -> { text.delete(0, 0) }, -> { text.replace(0, 0, "x") },
      -> { register.assign("x") }, -> { register.clear }, -> { set.insert("x") }, -> { set.remove("x") },
      *[text, register, set].map { |owner| -> { owner.receive(owner.snapshot) } },
      *[register, set].flat_map { |o| [-> { o.apply_batch([]) }, -> { o.set_limits(live_bindings: 1) }] }
    ]
    edits.each { |edit| assert_raises(FrozenError, &edit) }
    [text, register, set].each { |owner| owner.changes_since(owner.claim) }
    assert_equal [0, :empty, []], [text.length, register.read.kind, set.keys]
  end

  def test_records_and_frames_are_shareable_but_writers_are_not
    text, register, set = owners
    register_receipt = register.assign("x")
    records = [text.insert(0, "x"), register_receipt, register.read, set.insert("x"),
               set.receive(set.snapshot), set.changes_since(set.claim), set.limits]
    records.each { |record| assert Ractor.shareable?(record), record.class }
    [text, register, set].each do |owner|
      assert_raises(Ractor::Error) { Ractor.make_shareable(owner) }
      refute_predicate owner, :frozen?
    end
  end

  def test_other_ractors_are_refused
    experimental, Warning[:experimental] = Warning[:experimental], false
    refusal = Ractor.new do
      Rhapsode::Text.new(1, exclusive_station: 1)
    rescue StandardError => e
      e.class
    end
    assert_equal Ractor::UnsafeError, refusal.value
    text = owners.first
    assert_raises(TypeError) { Ractor.new(text) { |copy| copy } }
    text.insert(0, "kept")
    assert_equal "kept", text.text
  ensure
    Warning[:experimental] = experimental
  end

  def test_code_run_by_a_receipt_may_use_the_replica
    set = ObservedSet.new(1, exclusive_station: 1)
    nested = nil
    receipt = interrupting(-> { nested = set.insert("inner") }) { set.insert("outer") }
    assert_equal [1, 2], [receipt, nested].map { |applied| applied.events.first.counter }
    assert_equal %w[inner outer], set.keys
    # The edit stands even if its receipt is lost. A claim still finds it.
    peer = ObservedSet.new(1, exclusive_station: 2)
    [Interrupt, RuntimeError].each do |error|
      lost = -> { raise error }
      assert_raises(error) { interrupting(lost) { set.insert(error.name) } }
      missing = set.changes_since(peer.claim).change
      assert_raises(error) { interrupting(lost) { peer.receive(missing) } }
      assert_includes peer.keys, error.name
    end
    assert_equal set.snapshot, peer.snapshot
  end

  # Large identities and receipts give Ruby many chances to switch threads.
  def test_threads_can_share_a_replica
    set = ObservedSet.new((1 << 128) - 1, exclusive_station: 1)
    batch = [[:insert, "x"], [:remove, "x"]] * 200
    threads = Array.new(4) do
      Thread.new { Array.new(20) { set.apply_batch(batch).events.map(&:counter) } }
    end
    threads << Thread.new { 2_000.times { [set.identity, set.additions("x"), set.size] } }
    counters = threads.first(4).flat_map(&:value).flatten
    threads.last.join
    assert_equal (1..(4 * 20 * 400)).to_a, counters.sort
  end

  def test_owners_and_records_survive_collection_and_compaction
    text, register, set = owners
    records = nil
    stress, GC.stress = GC.stress, true
    begin
      text.insert(0, "é🐺")
      records = [register.assign("v"), set.apply_batch([[:insert, "a"], [:insert, "b"]])]
      refuse("LIMIT_EXCEEDED") { set.set_limits(live_bindings: 1) }
    ensure
      GC.stress = stress
    end
    GC.verify_compaction_references(expand_heap: true, toward: :empty)
    assert_equal "é🐺", text.text
    assert_equal register.read.element, records.first.events.first
    assert_equal set.additions("a") + set.additions("b"), records.last.events
    assert_equal %w[a b], ObservedSet.restore(set.snapshot, exclusive_station: 2).keys
  end
end
