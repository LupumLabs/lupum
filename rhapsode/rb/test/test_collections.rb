# frozen_string_literal: true

require_relative "helper"

class TestCollections < Minitest::Test
  include Helper
  include Rhapsode

  STATION = (1 << 32) - 1
  FAMILIES = {
    MultiValueRegister => [[:assign, "x"], [:clear]],
    ObservedSet => [[:insert, "x"], [:remove, "x"]]
  }.freeze

  # Runs a test against both families, naming the one that failed.
  def self.both(name, &body)
    FAMILIES.each do |family, edits|
      define_method("test_#{name}_#{family}") { instance_exec(family, edits, &body) }
    end
  end

  def test_concurrent_equal_assignments_and_resolution
    scope = { domain: 1 << 100, generation: (1 << 64) - 1 }
    a = MultiValueRegister.new((1 << 128) - 1, exclusive_station: 0, **scope)
    b = MultiValueRegister.restore(a.snapshot, exclusive_station: STATION)
    assert_equal RegisterRead.new(:empty, 0, nil, nil), a.read
    x, y = a.assign("x"), b.assign("x")
    assert_equal [ElementId.new(a.identity, 0, 1)], x.events
    assert_equal Identity.new(object: (1 << 128) - 1, **scope), b.identity
    assert_equal [true, false], Array.new(2) { b.receive(x.change).changed? }
    assert_equal a.identity, a.receive(y.change).identity
    assert_equal RegisterRead.new(:concurrent, 2, nil, nil), a.read
    assert_equal a.versions, b.versions
    assert_equal [[0, "x"], [STATION, "x"]], a.versions.map { |v| [v.element.station, v.value] }
    resolved = a.assign("")
    b.receive(resolved.change)
    assert_equal RegisterRead.new(:one, 1, resolved.events.first, ""), b.read
    [a.clear.change, y.change].each { |change| b.receive(change) }
    assert_equal :empty, b.read.kind
    assert_empty b.versions
  end

  def test_observed_removal_preserves_concurrent_addition_and_byte_order
    a, b = [1, 2].map { |station| ObservedSet.new(3, exclusive_station: station) }
    x = a.insert("k")
    b.receive(x.change)
    y = b.insert("k")
    assert_equal [1, 1], [b.size, b.length]
    assert_equal x.events + y.events, b.additions("k")
    remove = a.remove("k")
    assert_empty a
    a.receive(y.change)
    [remove, x].each { |edit| b.receive(edit.change) }
    assert_equal y.events, a.additions("k")
    assert_equal a.snapshot, b.snapshot
    a.apply_batch([[:insert, "k\0"], [:insert, ""], [:remove, "absent"]])
    assert_includes a, "k"
    refute_includes a, "absent"
    assert_equal ["", "k", "k\0"], a.keys
  end

  both :restore_bounded_sync_and_writer_frontier do |family, edits|
    a, b = [1, 2].map { |station| family.new(1, exclusive_station: station) }
    a.apply_batch(edits.first(1))
    before = a.snapshot
    restored = family.restore(before, exclusive_station: 1)
    assert_equal 1, restored.writer_station
    assert_equal 2, restored.apply_batch(edits.first(1)).events.first.counter
    delta = restored.changes_since(b.claim)
    full = restored.changes_since(b.claim, delta_dot_visits: 0)
    assert_equal %i[delta full_state], [delta.mode, full.mode]
    refuse("LIMIT_EXCEEDED", resource: :live_bindings) do
      restored.changes_since(b.claim, delta_dot_visits: 0, output: Limits.new(live_bindings: 0))
    end
    assert_equal [true, false], [delta, full].map { |reply| b.receive(reply.change).changed? }
    c = family.new(1, exclusive_station: 3)
    c.receive(restored.snapshot)
    assert_equal [restored.snapshot] * 2, [b.snapshot, c.snapshot]
    refuse("WRITER_AHEAD", station: 1, held: 1, incoming: 2) { a.receive(restored.snapshot) }
    refuse("WIRE") { family.restore(delta.change, exclusive_station: 7) }
    other = family.new(1, exclusive_station: 7, generation: 1)
    scopes = { expected: a.identity, received: other.identity }
    refuse("IDENTITY_MISMATCH", **scopes) { a.receive(other.snapshot) }
    refuse("IDENTITY_MISMATCH", **scopes) { a.changes_since(other.claim) }
    [a.claim, "", before[0...-1], before + "x", Rhapsode::Text.new(1, exclusive_station: 1).snapshot]
      .each { |frame| refuse("WIRE") { a.receive(frame) } }
    assert_equal before, a.snapshot
  end

  both :refusals_preserve_state_limits_and_next_event do |family, edits|
    a = family.new(0, exclusive_station: 0, limits: Limits.new(live_bindings: 0))
    b = family.new(0, exclusive_station: 1)
    change = b.apply_batch(edits.first(1)).change
    before = a.snapshot
    refuse("LIMIT_EXCEEDED", resource: :live_bindings, limit: 0, required: 1) { a.apply_batch(edits) }
    refuse("LIMIT_EXCEEDED", resource: :batch_operations, limit: 1, required: 2) do
      a.apply_batch(edits, max_operations: 1)
    end
    refuse("LIMIT_EXCEEDED") { a.receive(change) }
    refuse("LIMIT_EXCEEDED") { family.restore(b.snapshot, exclusive_station: 2, limits: a.limits) }
    refuse("LIMIT_EXCEEDED", required: 1025) { a.apply_batch([nil] * 1025) }
    [nil, [], [:bad], [:clear, nil], [edits[0][0]], [edits[0][0], :x], ["clear"], [:assign, "", ""]]
      .each { |edit| assert_raises(TypeError) { a.apply_batch([*edits, edit]) } }
    assert_equal before, a.snapshot
    a.set_limits(live_bindings: 1, context_stations: nil, context_exceptions: 3)
    assert_equal Limits.new(live_bindings: 1, context_exceptions: 3), a.limits
    assert_empty a.apply_batch([], max_operations: 0).events
    assert_equal [1, 2], a.apply_batch(edits).events.map(&:counter)
    assert_predicate a.receive(change), :changed?
    refuse("LIMIT_EXCEEDED", resource: :context_stations) { a.set_limits(context_stations: 0) }
    assert_equal 1_024, a.limits.context_stations
    a.set_limits(live_bindings: 9, context_exceptions: 0)
    3.times { change = b.apply_batch(edits.last(1)).change }
    if family == ObservedSet
      refuse("LIMIT_EXCEEDED", resource: :context_exceptions) { a.receive(change) }
    else # A register sends its compact state, whichever changes were lost.
      assert_predicate a.receive(change), :changed?
    end
  end

  both :conflicting_and_uncovered_bindings do |family, edits|
    a, b = Array.new(2) { family.new(1, exclusive_station: 2) }
    first = a.apply_batch(edits.first(1))
    before = a.snapshot
    conflict = b.apply_batch([[edits[0][0], "other"]]).change
    refuse("BINDING_CONFLICT", element: first.events.first) { a.receive(conflict) }
    # One live binding follows an empty context, so no dot covers it.
    set = family == ObservedSet
    store = set ? [1, 1, "x", 1, 2, 1].pack("NNa1NNQ>") : [1, 2, 1, 1, "x"].pack("NNQ>Na1")
    scope = [1, 0, 0, 0, 0].pack("x8Q>Q>Q>Q>")
    frame = ["RHAP", 1, set ? 2 : 1, 1].pack("a4CCC") + scope + [1, 0].pack("CN") + store
    refuse("UNCOVERED_BINDING", element: first.events.first) { a.receive(frame) }
    assert_equal before, a.snapshot
  end

  both :counter_exhaustion do |family, edits|
    # A single compact station row at the last counter, with no live bindings.
    tag = family == ObservedSet ? 2 : 1
    frame = ["RHAP", 1, tag, 3].pack("a4CCC") + ("\0" * 40) +
            [1, 1, 7, (1 << 64) - 1, 0, 0].pack("CNNQ>NN")
    a = family.restore(frame, exclusive_station: 7)
    refuse("COUNTER_EXHAUSTED", station: 7) { a.apply_batch(edits) }
    assert_equal frame, a.snapshot
  end

  both :arguments_are_strict_and_capped do |family, edits|
    [nil, 1.0, "1"].each do |wrong|
      assert_raises(TypeError) { family.new(wrong, exclusive_station: 0) }
      assert_raises(TypeError) { family.new(1, exclusive_station: wrong) }
      assert_raises(TypeError) { Limits.new(context_exceptions: wrong) }
    end
    [-1, 1 << 128].each { |id| assert_raises(RangeError) { family.new(id, exclusive_station: 1) } }
    assert_raises(RangeError) { family.new(1, exclusive_station: STATION + 1) }
    assert_raises(RangeError) { family.new(1, exclusive_station: 0, generation: 1 << 64) }
    assert_raises(TypeError) { family.new(1, exclusive_station: 0, limits: {}) }
    a = family.new(1, exclusive_station: 0, limits: nil)
    { live_bindings: 16_384, context_stations: 4_096, context_exceptions: 65_536 }.each do |name, cap|
      assert_raises(RangeError) { a.set_limits(name => cap + 1) }
      assert_raises(RangeError) { Limits.new(name => cap + 1) }
      assert_equal cap, Limits.new(name => cap).public_send(name)
    end
    assert_raises(RangeError) { a.changes_since(a.claim, delta_dot_visits: 1_048_577) }
    assert_raises(RangeError) { a.apply_batch([], max_operations: 1_025) }
    assert_raises(TypeError) { a.apply_batch(edits.each) }
    write = a.method(edits[0][0])
    [:x, 1, nil, [1]].each do |wrong|
      assert_raises(TypeError) { write.call(wrong) }
      assert_raises(TypeError) { a.receive(wrong) }
    end
    assert_raises(ArgumentError) { write.call("x" * 4_097) }
    assert_equal 1, write.call("x" * 4_096).events.first.counter
  end

  def test_a_lost_middle_assignment_shows_no_conflict
    a, b = [1, 2].map { |station| MultiValueRegister.new(1, exclusive_station: station) }
    first, _lost, third = %w[a b c].map { |value| a.assign(value).change }
    [first, third].each { |change| b.receive(change) }
    assert_equal [:one, "c"], [b.read.kind, b.read.value]
  end

  both :unknown_kinds_are_refused do |family, edits|
    a = family.new(1, exclusive_station: 1)
    a.apply_batch(edits.first(1))
    before = a.snapshot
    kind, item = edits[0]
    [:"#{kind}\0oops", kind.name.encode("UTF-16LE").to_sym, :unknown].each do |wrong|
      assert_raises(TypeError) { a.apply_batch([[wrong, item]]) }
    end
    assert_raises(TypeError) { a.apply_batch([[:"clear\0oops"]]) }
    assert_equal before, a.snapshot
  end

  def test_wide_integers_convert_natively
    owners = [2**64 - 1, 2**64, 2**64 + 1, 2**127, 2**128 - 1].to_h do |id|
      [id, MultiValueRegister.new(id, domain: id, exclusive_station: 1)]
    end
    # A conversion through `Kernel#Integer` would turn this into a fatal error.
    trace = TracePoint.new(:call, :c_call) { |call| raise if call.method_id == :Integer }
    ids = trace.enable { owners.transform_values { |owner| [owner.identity.object, owner.identity.domain] } }
    ids.each { |id, converted| assert_equal [id, id], converted }

    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    assert_raises(RangeError) { MultiValueRegister.new(1, exclusive_station: 1 << 2_000_000) }
    assert_operator Process.clock_gettime(Process::CLOCK_MONOTONIC) - started, :<, 1
  end

  def test_families_do_not_mix
    register = MultiValueRegister.new(0, exclusive_station: 0)
    set = ObservedSet.new(0, exclusive_station: 1)
    refuse("WIRE") { set.receive(register.assign("x").change) }
    refuse("WIRE") { register.changes_since(set.claim) }
    refuse("WIRE") { MultiValueRegister.restore(set.snapshot, exclusive_station: 1) }
  end

  # Equal bytes prove that each binding decodes what the other writes.
  def test_golden_frames_match_every_binding
    golden = golden("../../tests/fixtures/collections-v1.txt")
    sent = golden.transform_values { |frame| [frame].pack("H*") }
    pair = lambda do |family|
      [0x10111213, 7].map do |exclusive_station|
        family.new(0x000102030405060708090a0b0c0d0e0f, domain: 7, generation: 3, exclusive_station:)
      end
    end
    ada, bea = pair[MultiValueRegister]
    frames = { "register-assign" => ada.assign("draft").change,
               "register-concurrent" => bea.assign("\xff\0").change }
    ada.receive(sent["register-concurrent"])
    bea.receive(sent["register-assign"])
    assert_equal ["\xff\0".b, "draft"], ada.versions.map(&:value)
    frames["register-claim"] = bea.claim
    frames["register-batch"] = ada.apply_batch([[:clear], [:assign, ""]]).change
    frames["register-delta"] = ada.changes_since(sent["register-claim"]).change
    frames["register-snapshot"] = ada.snapshot
    frames["register-latest"] = ada.assign("final").change

    ada, bea = pair[ObservedSet]
    frames["set-insert"] = ada.insert("k").change
    bea.receive(sent["set-insert"])
    frames["set-concurrent"] = bea.insert("k").change
    frames["set-batch"] = ada.apply_batch([[:remove, "k"], [:insert, "k\0"], [:insert, ""]]).change
    frames["set-claim"] = bea.claim
    frames["set-delta"] = ada.changes_since(sent["set-claim"]).change
    ada.receive(sent["set-concurrent"])
    frames["set-snapshot"] = ada.snapshot
    assert_equal golden, hex(frames)
    restored = ObservedSet.restore(sent["set-snapshot"], exclusive_station: 9)
    assert_equal ["", "k", "k\0"], restored.keys
  end
end
