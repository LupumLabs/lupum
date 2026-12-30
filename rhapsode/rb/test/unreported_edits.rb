# frozen_string_literal: true

require_relative "helper"

# An edit whose change has no frame, in a library that gets none. Only `rake test` builds it,
# so the name keeps this suite out of `rake package`.
class TestUnreportedEdits < Minitest::Test
  include Helper

  def test_an_edit_stands_without_its_change_which_a_claim_fetches
    ada, bea = [1, 2].map { |station| Rhapsode::Text.new(1, exclusive_station: station) }
    refuse("ChangeUnavailable") { ada.insert(0, "a") }
    assert_equal "a", ada.text
    older = Rhapsode::Text.restore(ada.snapshot, exclusive_station: 1)
    refuse("ChangeUnavailable") { ada.insert(1, "b") }
    assert_equal "ab", ada.text
    # The second edit took the next counter.
    refuse("WriterBehind", station: 1, held: 1, incoming: 2) { older.receive(ada.snapshot) }
    bea.receive(ada.changes_since(bea.claim))
    assert_equal ada.snapshot, bea.snapshot
  end

  def test_a_collection_makes_no_edit_without_its_change
    COLLECTIONS.each do |kind, edits|
      writer = kind.new(1, exclusive_station: 1)
      before = [writer.snapshot, writer.claim]
      refuse("BufferUnavailable") { writer.public_send(*edits[0]) }
      refuse("BufferUnavailable") { writer.apply_batch(edits) }
      assert_equal before, [writer.snapshot, writer.claim]
    end
  end

  def test_receive_delta_reports_delta_unavailable_after_merge
    ada = Rhapsode::Text.new(9, exclusive_station: 1)
    bea = Rhapsode::Text.new(9, exclusive_station: 2)
    refuse("ChangeUnavailable") { ada.insert(0, "hi") }
    frame = ada.changes_since(bea.claim)
    refuse("DeltaUnavailable") { bea.receive_delta(frame) }
    assert_equal "hi", bea.text

    set_a = Rhapsode::ObservedSet.new(10, exclusive_station: 1)
    set_b = Rhapsode::ObservedSet.new(10, exclusive_station: 2)
    refuse("BufferUnavailable") { set_a.insert("k") }
    refuse("DeltaUnavailable") { set_b.receive_delta(set_a.snapshot) }

    huge_scope = Rhapsode::Scope.new((1 << 128) - 1, (1 << 128) - 1, (1 << 64) - 1)
    map_a = Rhapsode::ObservedMap.new(huge_scope, exclusive_station: 1)
    map_b = Rhapsode::ObservedMap.new(huge_scope, exclusive_station: 2)
    refuse("DeltaUnavailable") { map_b.receive_delta(map_a.snapshot) }

    if defined?(Rhapsode::DurableText)
      dir = slot
      manifest = Rhapsode::Manifest.new(document: 9, quotas: { 1 => 10, 2 => 10 }, operation_limit: 8)
      dt = closing(Rhapsode::DurableText.create(dir, manifest, exclusive_station: 2, max_checkpoint_bytes: 1 << 20))
      refuse("DeltaUnavailable") { dt.receive_delta(frame) }
      assert_equal "hi", dt.text
      dt.close
      reopened = closing(Rhapsode::DurableText.open(dir, manifest, exclusive_station: 2, max_checkpoint_bytes: 1 << 20))
      assert_equal "hi", reopened.text
    end
  end
end
