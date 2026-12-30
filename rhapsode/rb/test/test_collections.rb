# frozen_string_literal: true

require_relative "helper"
require "pp"

# Collections at the Ruby boundary. test_conformance.rb covers their behaviour.
class TestCollections < Minitest::Test
  include Helper
  include Rhapsode

  STATION = (1 << 32) - 1
  # The longest edits. A map spells the length of the key in four bytes of the same item.
  LONGEST = {
    MultiValueRegister => [[:assign, "v" * 4_096]],
    ObservedSet => [[:insert, "k" * 4_096]],
    ObservedMap => [[:put, "k" * 4_092, ""], [:put, "", "v" * 4_092], [:put, "k" * 92, "v" * 4_000]]
  }.freeze

  # Runs a test against every collection, naming the one that failed.
  def self.every(name, &body)
    COLLECTIONS.each do |kind, edits|
      define_method("test_#{name}_#{kind}") { instance_exec(kind, edits, &body) }
    end
  end

  def held(replica)
    [replica.snapshot, replica.claim]
  end

  def test_records_are_values
    scope = Scope.new(object: 5, domain: 1, generation: 0)
    a, b = [1, 2].map { |station| MultiValueRegister.new(scope, exclusive_station: station) }
    assert_equal [scope, 1], [a.scope, a.station]
    assert_equal Scope.new(5, 0, 0), MultiValueRegister.new(5, exclusive_station: 1).scope
    assert_equal Read.new(:empty, 0, nil, nil), a.read
    applied = a.assign("x")
    assert_equal [ElementId.new(a.scope, 1, 1)], applied.events
    assert_equal Read.new(:one, 1, applied.events.first, "x"), a.read
    b.assign("y")
    assert_equal [true, false], Array.new(2) { b.receive(applied.change) }
    assert_equal Read.new(:concurrent, 2, nil, nil), b.read
    a.assign("\xff\0") # Invalid as UTF-8, which nothing asks of a value.
    assert_equal "\xff\0".b, a.read.value
  end

  def test_a_set_is_a_container
    set = ObservedSet.new(3, exclusive_station: 1)
    assert_empty set
    2.times { set.insert("k") }
    refute_empty set
    assert_includes set, "k"
    refute_includes set, "absent"
    assert_equal [1, 1], [set.size, set.length]
    set.remove("k")
    assert_empty set
  end

  def test_a_map_is_a_container_whose_keys_read_as_registers
    a, b = [1, 2].map { |station| ObservedMap.new(3, exclusive_station: station) }
    assert_empty a
    assert_equal [Read.new(:empty, 0, nil, nil), []], [a.get("k"), a.versions("k")]
    first = a.put("k", "v").events
    assert_equal [ElementId.new(a.scope, 1, 1)], first
    assert_equal Read.new(:one, 1, first.last, "v"), a.get("k")
    # A present key is removed and put, and the last event is that of the value.
    second = a.put("k", "\xff\0")
    assert_equal [2, 3], second.events.map(&:counter)
    assert_equal [Version.new(second.events.last, "\xff\0".b)], a.versions("k")
    theirs = b.put("k", "\xff\0")
    assert_equal [true, false], Array.new(2) { a.receive(theirs.change) }
    assert_equal Read.new(:concurrent, 2, nil, nil), a.get("k")
    assert_equal [*second.events.last(1), *theirs.events], a.versions("k").map(&:element)
    a.put("", "k")
    refute_empty a
    assert_equal [["", "k"], 2, 2], [a.keys, a.size, a.length]
    assert_includes a, "k"
    refute_includes a, "v"
    a.remove("k")
    assert_equal [[""], :empty], [a.keys, a.get("k").kind]
    %i[[] []=].each { |name| refute_respond_to a, name }
  end

  def test_limits_have_defaults
    defaults = { max_live: 16_384, max_stations: 1_024, max_runs: 65_536, max_keys: 16_384, max_versions: 1_024 }
    assert_equal defaults, CollectionLimits.new.to_h
    assert_equal defaults.merge(max_live: 1, max_stations: 2), CollectionLimits.new(1, 2).to_h
    assert_equal defaults.merge(max_keys: 3), CollectionLimits.new.with(max_keys: 3).to_h
    assert_raises(ArgumentError) { CollectionLimits.new(stations: 1) }
  end

  every :limits_left_out_or_nil_stay_as_they_are do |kind, _|
    a = kind.new(0, exclusive_station: 0, limits: CollectionLimits.new(max_live: 0))
    a.set_limits(max_live: 1, max_stations: nil, max_runs: 3)
    assert_equal CollectionLimits.new(max_live: 1, max_runs: 3), a.limits
    a.set_limits(max_keys: 4, max_versions: 5)
    assert_equal CollectionLimits.new(1, 1_024, 3, 4, 5), a.limits
  end

  every :a_batch_is_read_before_it_is_applied do |kind, edits|
    # No edit is tried before all are read, so having no room for one never shows.
    a = kind.new(0, exclusive_station: 0, limits: CollectionLimits.new(max_live: 0))
    before = held(a)
    name, *items = edits[0]
    rest = items.drop(1)
    [nil, [], [:bad], [:clear, nil], ["clear"], [:"clear\0oops"], [name, *rest], [*edits[0], ""],
     [name, :x, *rest], [name, *rest, :x], [name.name, *items], [:"#{name}\0oops", *items],
     [name.name.encode("UTF-16LE").to_sym, *items]]
      .each { |edit| assert_raises(TypeError, edit.inspect) { a.apply_batch([edits[0], edit]) } }
    [edits.each, nil, edits.to_h { |edit| [edit, 1] }].each { |wrong| assert_raises(TypeError) { a.apply_batch(wrong) } }
    assert_equal before, held(a)
    a.set_limits(max_live: 1)
    # What a batch adds and takes back never left its writer, so its end is no event.
    assert_equal [1], a.apply_batch(edits).events.map(&:counter)
  end

  every :a_refused_edit_moves_nothing_and_spends_no_counter do |kind, edits|
    a = kind.new(0, exclusive_station: 0, limits: CollectionLimits.new(max_live: 0))
    before = held(a)
    [-> { a.public_send(*edits[0]) }, -> { a.apply_batch([*edits, edits[0]]) }].each do |edit|
      refuse("LimitExceeded", resource: :live, limit: 0, required: 1, &edit)
      assert_equal before, held(a)
    end
    a.set_limits(max_live: 1)
    assert_equal [1], a.public_send(*edits[0]).events.map(&:counter)
  end

  every :a_batch_can_have_any_number_of_edits do |kind, edits|
    a, b = [1, 2].map { |station| kind.new(0, exclusive_station: station) }
    applied = a.apply_batch(edits[0, 1] * 3_000)
    assert_equal (1..3_000).to_a, applied.events.map(&:counter)
    assert_equal true, b.receive(applied.change)
    assert_equal a.snapshot, b.snapshot
  end

  every :an_item_has_at_most_as_many_bytes_as_a_frame_takes do |kind, edits|
    LONGEST.fetch(kind).each do |longest|
      a, b = [1, 2].map { |station| kind.new(0, exclusive_station: station) }
      before = held(a)
      longer = [*longest[..-2], "#{longest.last}x"]
      assert_raises(ArgumentError) { a.public_send(*longer) }
      assert_raises(ArgumentError) { a.apply_batch([edits[0], longer]) }
      assert_equal before, held(a)
      applied = a.public_send(*longest)
      assert_equal [1], applied.events.map(&:counter)
      assert_equal true, b.receive(applied.change)
      assert_equal a.snapshot, kind.restore(b.snapshot, exclusive_station: 3).snapshot
    end
  end

  def test_iteration_shows_what_was_there_at_its_start
    set, map = ObservedSet.new(1, exclusive_station: 1), ObservedMap.new(1, exclusive_station: 1)
    %w[b a].each { |key| set.insert(key) && map.put(key, key * 2) }
    seen = []
    # An edit from within is no iteration over a borrowed replica, and moves nothing that is to come.
    assert_same(set, set.each { |key| seen << key && set.keys.each { |held| set.remove(held) } })
    assert_same(map, map.each { |key, read| seen << [key, read.value] && map.keys.each { |held| map.remove(held) } })
    assert_equal ["a", "b", %w[a aa], %w[b bb]], seen
    assert_equal [0, 0, [], []], [set.size, map.size, set.each.to_a, map.to_a]
    # An enumerator begins with its first item.
    set.each.tap { |over| set.insert("late") && assert_equal("late", over.next) }
    set.remove("late")
    assert_equal :stopped, set.tap { set.insert("k") }.each { break :stopped }
    map.put("k", "v")
    assert_equal({ "k" => map.get("k") }, map.to_h)
    assert_equal [true, true, true, false], [set.member?("k"), map.member?("k"), map.key?("k"), map.key?("v")]
    assert_equal [%w[K], ["k"]], [set.map(&:upcase), set.freeze.first(1)]
  end

  def test_records_show_what_they_are_but_not_what_was_stored
    map = ObservedMap.new(Scope.new(1, 2, 3), exclusive_station: 4)
    applied = map.put("secret", "secret")
    element = applied.events.first.inspect
    base = Text.new(5, exclusive_station: 1).tap { |text| text.insert(0, "secret") }.snapshot
    manifest = Manifest.new(document: 5, quotas: { 1 => 7 }, operation_limit: 8, max_retained: 20, base:)
    {
      map.get("secret") => "Read kind=:one, versions=1, element=#{element}, value=<6 bytes>",
      map.get("other") => "Read kind=:empty, versions=0, element=nil, value=nil",
      map.versions("secret").first => "Version element=#{element}, value=<6 bytes>",
      applied => "Applied change=<#{applied.change.bytesize} bytes>, events=<1 events>",
      manifest => "Manifest document=5, quotas=<1 stations>, operation_limit=8, max_retained=20, " \
                  "base=<#{base.bytesize} bytes>"
    }.each do |record, shown|
      assert_equal ["#<data Rhapsode::#{shown}>"] * 3, [record.inspect, record.to_s, record.pretty_inspect.chomp]
    end
  end

  def test_peek_reads_the_start_of_any_frame
    # Records have no type here, but a frame of a Rust peer can hold them. Nothing is verified.
    header = "RHAP\x01\x05\x04".b + ["\0" * 39, 3].pack("a*C")
    told = Header.new(:records, :abridged_claim, Scope.new(0, 0, 3))
    [header, "#{header}damaged".b].each { |frame| assert_equal told, Rhapsode.peek(frame) }
    ["", header[..-2], header[1..]].each { |wrong| refuse("InvalidFormat") { Rhapsode.peek(wrong) } }
    [nil, :RHAP, header.bytes].each { |wrong| assert_raises(TypeError) { Rhapsode.peek(wrong) } }
  end

  def test_a_key_can_be_looked_up_whether_or_not_it_has_room_for_a_value
    map = ObservedMap.new(0, exclusive_station: 0)
    key = "k" * 4_096
    assert_equal [false, :empty, [], []], [map.include?(key), map.get(key).kind, map.versions(key), map.remove(key).events]
    %i[include? get versions remove].each { |name| assert_raises(ArgumentError) { map.public_send(name, "#{key}k") } }
  end

  every :arguments_are_strict_and_capped do |kind, edits|
    [nil, 1.0, "1"].each do |wrong|
      assert_raises(TypeError) { kind.new(wrong, exclusive_station: 0) }
      assert_raises(TypeError) { kind.new(1, exclusive_station: wrong) }
      assert_raises(TypeError) { CollectionLimits.new(max_runs: wrong) }
    end
    [-1, 1 << 128].each { |id| assert_raises(RangeError) { kind.new(id, exclusive_station: 1) } }
    assert_raises(RangeError) { kind.new(1, exclusive_station: STATION + 1) }
    assert_raises(TypeError) { kind.new([1, 0, 0], exclusive_station: 0) }
    # A scope is refused where it is written.
    [[-1, 0, 0], [0, 1 << 128, 0], [0, 0, 1 << 64]].each { |parts| assert_raises(RangeError) { Scope.new(*parts) } }
    assert_raises(TypeError) { Scope.new(1.0, 0, 0) }
    assert_raises(TypeError) { kind.new(1, exclusive_station: 0, limits: {}) }
    a = kind.new(1, exclusive_station: 0, limits: nil)
    { max_live: 16_384, max_stations: 4_096, max_runs: 65_536, max_keys: 16_384, max_versions: 16_384 }.each do |name, cap|
      assert_raises(RangeError) { a.set_limits(name => cap + 1) }
      assert_raises(RangeError) { CollectionLimits.new(name => cap + 1) }
      a.set_limits(name => cap)
      assert_equal [cap, cap], [a.limits, CollectionLimits.new(name => cap)].map(&name)
    end
    name, *items = edits[0]
    [:x, 1, nil, [1]].each do |wrong|
      items.each_index { |at| assert_raises(TypeError) { a.public_send(name, *items[0...at], wrong, *items.drop(at + 1)) } }
      assert_raises(TypeError) { a.receive(wrong) }
      assert_raises(TypeError) { a.changes_since(wrong) }
      assert_raises(TypeError) { kind.restore(wrong, exclusive_station: 0) }
    end
    # One byte more than the longest frame. At the cap it is read, and is none.
    long = "\0" * 70_336_571
    refuse("InvalidFormat") { a.receive(long) }
    long += "\0"
    [-> { a.receive(long) }, -> { a.changes_since(long) }, -> { kind.restore(long, exclusive_station: 0) }]
      .each { |call| assert_raises(ArgumentError, &call) }
  end

  every :frames_of_another_family_are_refused do |kind, edits|
    replica, text = kind.new(1, exclusive_station: 1), Text.new(1, exclusive_station: 2)
    before = held(replica)
    text.insert(0, "x")
    others = COLLECTIONS.except(kind).map do |other, (edit, _)|
      other.new(1, exclusive_station: 2).tap { |owner| owner.public_send(*edit) }
    end
    [text, *others].each do |other|
      refuse("Unexpected") { replica.receive(other.snapshot) }
      refuse("Unexpected") { replica.changes_since(other.claim) }
      refuse("Unexpected") { kind.restore(other.snapshot, exclusive_station: 3) }
    end
    assert_equal before, held(replica)
    change = replica.public_send(*edits[0]).change
    refuse("Unexpected") { text.receive(change) }
    assert_equal "x", text.text
  end

  def test_wide_integers_convert_natively
    owners = [2**64 - 1, 2**64, 2**64 + 1, 2**127, 2**128 - 1].to_h do |id|
      [id, MultiValueRegister.new(Scope.new(id, id, 0), exclusive_station: 1)]
    end
    # A conversion through `Kernel#Integer` would turn this into a fatal error.
    trace = TracePoint.new(:call, :c_call) { |call| raise if call.method_id == :Integer }
    ids = trace.enable { owners.transform_values { |owner| [owner.scope.object, owner.scope.domain] } }
    ids.each { |id, converted| assert_equal [id, id], converted }

    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    assert_raises(RangeError) { MultiValueRegister.new(1, exclusive_station: 1 << 2_000_000) }
    assert_operator Process.clock_gettime(Process::CLOCK_MONOTONIC) - started, :<, 1
  end
end
