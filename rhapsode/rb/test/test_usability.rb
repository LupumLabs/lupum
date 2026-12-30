# frozen_string_literal: true

require_relative "helper"

class TestUsability < Minitest::Test
  include Helper

  def apply_deltas(text, deltas)
    chars = text.chars
    deltas.each do |delta|
      case delta
      when Rhapsode::TextDelete
        chars.slice!(delta.start...delta.end)
      when Rhapsode::TextInsert
        chars.insert(delta.offset, *delta.text.chars)
      else
        flunk "unexpected delta: #{delta.inspect}"
      end
    end
    chars.join
  end

  def test_text_slice_receive_delta_anchor_coords_and_compact_snapshot
    a = Rhapsode::Text.new(101, exclusive_station: 1)
    b = Rhapsode::Text.new(101, exclusive_station: 2)

    c1 = a.insert(0, "a🚀\nb")
    deltas = b.receive_delta(c1)
    assert_equal "a🚀\nb", apply_deltas("", deltas)
    assert_equal "a🚀\nb", b.text
    assert_equal [], b.receive_delta(c1)
    assert_equal "🚀\n", b.slice(1, 3)
    refuse("InvalidRange", start: 3, end: 2, length: 4) { b.slice(3, 2) }

    # Redaction hides private inserted text in inspect/to_s, and records are frozen & Ractor-shareable.
    insert_delta = deltas.find { |d| d.is_a?(Rhapsode::TextInsert) }
    refute_includes insert_delta.inspect, "🚀"
    assert_includes insert_delta.inspect, "text=<#{insert_delta.text.bytesize} bytes>"
    assert insert_delta.text.frozen?
    assert Ractor.shareable?(insert_delta)
    assert_raises(FrozenError) { insert_delta.text << "!" }

    # Mixed delete + insert replacement delta verifies TextDelete fields and sequential ordering.
    c_rep = a.replace(1, 3, "XY")
    rep_deltas = b.receive_delta(c_rep)
    assert_equal [Rhapsode::TextDelete.new(1, 3), Rhapsode::TextInsert.new(1, "XY")], rep_deltas
    assert_equal "aXYb", apply_deltas("a🚀\nb", rep_deltas)
    assert_equal "aXYb", b.text
    rep_deltas.each { |d| assert Ractor.shareable?(d) }

    # Restore original text before anchor + coord checks.
    c_restore = a.replace(1, 3, "🚀\n")
    b.receive_delta(c_restore)
    assert_equal "a🚀\nb", b.text

    # Sticky anchors with :left / :right / string bias and oversized bias refusal.
    left = b.anchor_at(1, :left)
    right = b.anchor_at(1, "right")
    assert_equal Encoding::ASCII_8BIT, left.encoding
    assert left.frozen?
    assert_equal 38, left.bytesize

    c2 = a.insert(1, "X")
    deltas2 = b.receive_delta(c2)
    assert_equal "aX🚀\nb", apply_deltas("a🚀\nb", deltas2)
    assert_equal 1, b.resolve_anchor(left)
    assert_equal 2, b.resolve_anchor(right)

    # Unseen anchor resolves to nil; wrong document refuses DocumentMismatch; corrupt refuses InvalidFormat.
    unseen_peer = Rhapsode::Text.new(101, exclusive_station: 3)
    unseen_peer.insert(0, "z")
    unseen_anchor = unseen_peer.anchor_at(1, :left)
    assert_nil b.resolve_anchor(unseen_anchor)

    other_doc = Rhapsode::Text.new(999, exclusive_station: 1)
    other_doc.insert(0, "q")
    refuse("DocumentMismatch") { b.resolve_anchor(other_doc.anchor_at(0)) }
    refuse("InvalidFormat") { b.resolve_anchor("bad") }
    assert_raises(ArgumentError) { b.anchor_at(0, "🚀" * 100_000) }
    assert_raises(ArgumentError) { b.anchor_at(0, :middle) }
    assert_raises(ArgumentError) { b.anchor_at(0, :"left\0oops") }
    assert_raises(ArgumentError) { b.anchor_at(0, :"right\0extra") }
    assert_raises(ArgumentError) { b.anchor_at(0, ("a" * 1000).to_sym) }
    assert_raises(TypeError) { b.anchor_at(0, nil) }

    # Low max_retained receiver rejects over-limit frame without buffering 42 MB.
    tiny = Rhapsode::Text.new(101, exclusive_station: 4, max_retained: 1)
    refuse("LimitExceeded") { tiny.receive_delta(c1) }
    assert_equal "", tiny.text

    # Coordinate conversions on "aX🚀\nb" (scalars: 5, utf16: 6, utf8: 8, lines: 2).
    assert_equal 6, b.utf16_length
    assert_equal 8, b.utf8_length
    assert_equal 2, b.line_count
    assert_equal 2, b.scalar_to_utf16(2)
    assert_equal 4, b.scalar_to_utf16(3)
    assert_equal 3, b.utf16_to_scalar(4)
    refuse("InvalidUtf16Boundary") { b.utf16_to_scalar(3) }
    assert_equal 6, b.scalar_to_utf8(3)
    assert_equal 3, b.utf8_to_scalar(6)
    refuse("InvalidUtf8Boundary") { b.utf8_to_scalar(3) }
    assert_equal Rhapsode::LineCol.new(1, 0), b.offset_to_line_col(4)
    assert_equal 5, b.line_col_to_offset(1, 1)
    refuse("LineOutOfBounds") { b.line_col_to_offset(9, 0) }

    # Generation rollover via compact_snapshot (both omitted and explicit max_retained: nil).
    b.delete(0, 1) # "X🚀\nb" (4 scalars, 1 tombstone)
    base_g2 = b.compact_snapshot(102, seed_station: 0)
    assert_equal base_g2, b.compact_snapshot(102, seed_station: 0, max_retained: nil)
    assert_equal Encoding::ASCII_8BIT, base_g2.encoding
    restored = Rhapsode::Text.restore(base_g2, exclusive_station: 1)
    assert_equal 102, restored.document
    assert_equal "X🚀\nb", restored.text
    refuse("SameDocument") { b.compact_snapshot(101, seed_station: 0) }
    refuse("LimitExceeded", limit: 2, required: 4) { b.compact_snapshot(102, seed_station: 0, max_retained: 2) }
  end

  def test_collections_receive_delta_and_redaction
    s1 = Rhapsode::ObservedSet.new(201, exclusive_station: 1)
    s2 = Rhapsode::ObservedSet.new(201, exclusive_station: 2)
    c_add = s1.insert("alpha").change
    d1 = s2.receive_delta(c_add)
    assert_equal ["alpha".b], d1.added
    assert_equal [], d1.removed
    assert d1.added.frozen?
    assert d1.removed.frozen?
    assert Ractor.shareable?(d1)
    refute_includes d1.inspect, "alpha"

    c_rem = s1.remove("alpha").change
    d2 = s2.receive_delta(c_rem)
    assert_equal [], d2.added
    assert_equal ["alpha".b], d2.removed

    m1 = Rhapsode::ObservedMap.new(202, exclusive_station: 1)
    m2 = Rhapsode::ObservedMap.new(202, exclusive_station: 2)
    c_put = m1.put("k", "v1").change
    md1 = m2.receive_delta(c_put)
    assert_equal 1, md1.changes.size
    assert_equal "k".b, md1.changes[0].key
    assert_equal :one, md1.changes[0].change.kind
    assert_equal "v1".b, md1.changes[0].change.value
    assert Ractor.shareable?(md1)
    refute_includes md1.inspect, "v1"

    # Concurrent put produces :concurrent delta.
    m3 = Rhapsode::ObservedMap.new(202, exclusive_station: 3)
    c_conc = m3.put("k", "v2").change
    md2 = m2.receive_delta(c_conc)
    assert_equal :concurrent, md2.changes[0].change.kind
    assert_equal 2, md2.changes[0].change.versions

    # Removing both versions produces :empty delta.
    m1.receive(c_conc)
    c_del = m1.remove("k").change
    md3 = m2.receive_delta(c_del)
    assert_equal :empty, md3.changes[0].change.kind
  end

  def test_durable_text_usability_and_rollover
    skip "DurableText requires Unix" unless defined?(Rhapsode::DurableText)
    dir = slot
    manifest = Rhapsode::Manifest.new(document: 301, quotas: { 1 => 100, 2 => 100 }, operation_limit: 16)
    peer = Rhapsode::Text.new(301, exclusive_station: 2)
    c1 = peer.insert(0, "hi🚀\nend")

    dt = closing(Rhapsode::DurableText.create(dir, manifest, exclusive_station: 1, max_checkpoint_bytes: 1 << 20))
    deltas = dt.receive_delta(c1)
    assert_equal "hi🚀\nend", apply_deltas("", deltas)
    assert_equal "🚀\ne", dt.slice(2, 5)
    anchor = dt.anchor_at(3, :right)
    assert_equal 3, dt.resolve_anchor(anchor)
    assert_equal 8, dt.utf16_length
    assert_equal 10, dt.utf8_length
    assert_equal 2, dt.line_count
    assert_equal Rhapsode::LineCol.new(1, 0), dt.offset_to_line_col(4)
    assert_equal 7, dt.line_col_to_offset(1, 3)
    refuse("InvalidUtf16Boundary") { dt.utf16_to_scalar(3) }

    base_g2 = dt.compact_snapshot(302, seed_station: 0)
    assert_equal base_g2, dt.compact_snapshot(302, seed_station: 0, max_retained: nil)
    dir_g2 = slot
    m2 = Rhapsode::Manifest.new(
      document: 302,
      quotas: { 0 => 0, 1 => 100, 2 => 100 },
      operation_limit: 16,
      base: base_g2
    )
    dt2 = closing(Rhapsode::DurableText.create(dir_g2, m2, exclusive_station: 1, max_checkpoint_bytes: 1 << 20))
    assert_equal "hi🚀\nend", dt2.text
    dt2.insert(dt2.next_operation, dt2.view_version, 7, "!")
    assert_equal "hi🚀\nend!", dt2.text
    dt2.close
    reopened_g2 = closing(Rhapsode::DurableText.open(dir_g2, m2, exclusive_station: 1, max_checkpoint_bytes: 1 << 20))
    assert_equal "hi🚀\nend!", reopened_g2.text

    dt.close
    reopened = closing(Rhapsode::DurableText.open(dir, manifest, exclusive_station: 1, max_checkpoint_bytes: 1 << 20))
    assert_equal "hi🚀\nend", reopened.text
    assert_equal [], reopened.receive_delta(c1)
  end

  def test_fiber_suspension_during_delta_construction_is_safe
    a = Rhapsode::Text.new(401, exclusive_station: 1)
    payload = "h" * 4096

    # Repeatedly suspend a Fiber inside Rhapsode::TextInsert lookup and abandon it.
    found = Rhapsode.const_get(:TextInsert)
    20.times do |idx|
      b = Rhapsode::Text.new(401, exclusive_station: 2)
      frame = idx == 0 ? a.insert(0, payload) : a.snapshot
      Rhapsode.send(:remove_const, :TextInsert)
      Rhapsode.define_singleton_method(:const_missing) do |missing|
        missing == :TextInsert or super(missing)
        const_set(:TextInsert, found)
        Fiber.yield :suspended
        found
      end
      begin
        fiber = Fiber.new { b.receive_delta(frame) }
        assert_equal :suspended, fiber.resume
        fiber = nil
        GC.start
      ensure
        Rhapsode.singleton_class.remove_method(:const_missing) if Rhapsode.respond_to?(:const_missing)
        Rhapsode.const_set(:TextInsert, found) unless Rhapsode.const_defined?(:TextInsert, false)
      end
      assert_equal payload, b.text
    end

    # Suspend a Fiber inside Rhapsode::Scope lookup during ObservedMap#receive_delta
    # with a populated snapshot and abandon it before any mutation or Change allocation.
    m_src = Rhapsode::ObservedMap.new(405, exclusive_station: 1)
    64.times { |i| m_src.put("k#{i}", "v" * 512) }
    snap = m_src.snapshot
    found_scope = Rhapsode.const_get(:Scope)
    10.times do
      m_dst = Rhapsode::ObservedMap.new(405, exclusive_station: 2)
      Rhapsode.send(:remove_const, :Scope)
      Rhapsode.define_singleton_method(:const_missing) do |missing|
        missing == :Scope or super(missing)
        const_set(:Scope, found_scope)
        Fiber.yield :suspended_scope
        found_scope
      end
      begin
        fiber = Fiber.new { m_dst.receive_delta(snap) }
        assert_equal :suspended_scope, fiber.resume
        fiber = nil
        GC.start
      ensure
        Rhapsode.singleton_class.remove_method(:const_missing) if Rhapsode.respond_to?(:const_missing)
        Rhapsode.const_set(:Scope, found_scope) unless Rhapsode.const_defined?(:Scope, false)
      end
      assert_equal 0, m_dst.size
    end
  end

  def test_no_memory_error_during_delta_build_maps_to_delta_unavailable
    # Text: NoMemoryError inside TextInsert lookup maps to DeltaUnavailable; merge survives.
    a = Rhapsode::Text.new(402, exclusive_station: 1)
    b = Rhapsode::Text.new(402, exclusive_station: 2)
    frame = a.insert(0, "survives")
    finding(:TextInsert, -> { raise NoMemoryError, "simulated oom" }) do
      refuse("DeltaUnavailable") { b.receive_delta(frame) }
    end
    assert_equal "survives", b.text
    assert_equal [], b.receive_delta(frame)

    # ObservedSet: nonempty addition survives DeltaUnavailable.
    s1 = Rhapsode::ObservedSet.new(403, exclusive_station: 1)
    s2 = Rhapsode::ObservedSet.new(403, exclusive_station: 2)
    sf = s1.insert("kept").change
    finding(:SetDelta, -> { raise NoMemoryError, "simulated oom" }) do
      refuse("DeltaUnavailable") { s2.receive_delta(sf) }
    end
    assert s2.include?("kept")
    assert_equal Rhapsode::SetDelta.new([], []), s2.receive_delta(sf)

    # ObservedMap: nonempty put with max u128 Scope survives DeltaUnavailable across ElementId/MapDelta.
    huge_scope = Rhapsode::Scope.new((1 << 128) - 1, (1 << 128) - 1, (1 << 64) - 1)
    m1 = Rhapsode::ObservedMap.new(huge_scope, exclusive_station: 1)
    m2 = Rhapsode::ObservedMap.new(huge_scope, exclusive_station: 2)
    mf = m1.put("k", "v").change
    finding(:ElementId, -> { raise NoMemoryError, "simulated oom" }) do
      refuse("DeltaUnavailable") { m2.receive_delta(mf) }
    end
    assert_equal "v".b, m2.get("k").value
    assert_equal Rhapsode::MapDelta.new([]), m2.receive_delta(mf)

    m3 = Rhapsode::ObservedMap.new(huge_scope, exclusive_station: 3)
    finding(:MapDelta, -> { raise NoMemoryError, "simulated oom" }) do
      refuse("DeltaUnavailable") { m3.receive_delta(mf) }
    end
    assert_equal "v".b, m3.get("k").value
    assert_equal Rhapsode::MapDelta.new([]), m3.receive_delta(mf)
  end
end
