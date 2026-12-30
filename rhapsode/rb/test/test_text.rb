# frozen_string_literal: true

require_relative "helper"

# Text at the Ruby boundary. test_conformance.rb covers its behaviour.
class TestText < Minitest::Test
  include Helper

  def text(**options)
    Rhapsode::Text.new(1, exclusive_station: 1, **options)
  end

  def test_text_is_transcoded_and_invalid_bytes_are_refused
    doc = text
    assert_empty doc
    doc.insert(0, "é".encode("ISO-8859-1"))
    doc.insert(1, "🐺\0".encode("UTF-16LE"))
    Thread.new { doc.insert(3, "!".b) }.join # A text belongs to no thread.
    assert_equal ["é🐺\0!", 4, Encoding::UTF_8], [doc.to_s, doc.length, doc.text.encoding]
    before = doc.snapshot
    ["\xff", "\xed\xa0\x80", "é".b].each do |wrong|
      assert_raises(EncodingError) { doc.insert(0, wrong) }
    end
    assert_equal before, doc.snapshot
  end

  def test_an_error_carries_only_its_own_fields
    error = refuse("InvalidRange", start: 0, end: 5, length: 0, limit: nil, station: nil) { text.delete(0, 5) }
    assert_equal "invalid scalar range 0..5 for text of length 0", error.message
  end

  def test_arguments_are_never_coerced
    called = []
    sly = Class.new.new
    %i[to_int to_i to_str to_s name inspect].each do |name|
      [sly, sly.class].each { |target| target.define_singleton_method(name) { called << name } }
    end
    doc = text
    [nil, 0.0, "0", sly].each do |wrong|
      assert_raises(TypeError) { Rhapsode::Text.new(wrong, exclusive_station: 1) }
      assert_raises(TypeError) { text(exclusive_station: wrong) }
      assert_raises(TypeError) { text(max_retained: wrong) }
      assert_raises(TypeError) { doc.insert(wrong, "x") }
    end
    [nil, :x, 1, ["x"], sly].each do |wrong|
      assert_raises(TypeError) { doc.insert(0, wrong) }
      assert_raises(TypeError) { doc.receive(wrong) }
      assert_raises(TypeError) { doc.changes_since(wrong) }
      assert_raises(TypeError) { Rhapsode::Text.restore(wrong, exclusive_station: 1) }
    end
    assert_empty called
    assert_empty doc
  end

  def test_arguments_out_of_range_are_refused
    [-1, -(1 << 100_000), -(10**200_000), 1 << 128].each do |id|
      assert_raises(RangeError) { Rhapsode::Text.new(id, exclusive_station: 1) }
    end
    [-1, -(1 << 100_000), 1 << 32].each { |id| assert_raises(RangeError) { text(exclusive_station: id) } }
    assert_raises(RangeError) { text(max_retained: Rhapsode::Text::MAX_RETAINED + 1) }
    assert_raises(RangeError) { text.insert(-1, "x") }
    assert_raises(RangeError) { text.slice(-(1 << 100_000), 0) }
    assert_raises(RangeError) { text.slice(-(10**200_000), 0) }
    assert_raises(Rhapsode::Error) { text.changes_since("\0" * 28_000_035) }
    assert_raises(ArgumentError) { text.changes_since("\0" * 28_000_036) }
    assert_raises(ArgumentError) { Rhapsode::Text.new(1) }
    assert_raises(ArgumentError) { text(retained: 1) }
    assert_raises(ArgumentError) { Rhapsode::Text.new(1, { exclusive_station: 1 }) }
  end

  def test_the_length_limit_counts_characters_in_every_encoding
    doc = text(max_retained: 1)
    assert_raises(ArgumentError) { doc.insert(0, "a" * 1_000_001) }
    # With and without a byte order mark.
    %w[UTF-32 UTF-16 ISO-2022-JP].each do |encoding|
      refuse("LimitExceeded") { doc.insert(0, ("aあ" * 500_000).encode(encoding)) }
      assert_raises(ArgumentError) { doc.insert(0, ("aあ" * 500_000 + "a").encode(encoding)) }
    end
    widest = ("한".unicode_normalize(:nfd) * 1_000_000).force_encoding("UTF8-MAC")
    refuse("LimitExceeded") { doc.insert(0, widest) }
    # Redundant escapes can spend any number of bytes on one character.
    escapes = ("\e(B" * 3_000_000 + "x").force_encoding("ISO-2022-JP")
    error = assert_raises(ArgumentError) { doc.insert(0, escapes) }
    assert_match(/9000000 bytes/, error.message)
  end
end
