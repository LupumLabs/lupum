# frozen_string_literal: true

require_relative "helper"
require "rbconfig"
require "zlib"

# Cross-binding error parity, 28 MB claim ceiling, and GC/compaction soak checks.
class TestSoak < Minitest::Test
  include Helper
  include Rhapsode

  CLAIM_MAX_BYTES = 28_000_035
  COLLECTION_FRAME_MAX_BYTES = 70_336_571

  def envelope(version, family, kind, body = "".b)
    payload = "RHAP".b + [version, family, kind].pack("CCC") + body
    payload + [Zlib.crc32(payload)].pack("N")
  end

  def test_error_code_limit_and_claim_ceiling_parity
    doc = Text.new(1, exclusive_station: 1, max_retained: 4)
    other_doc = Text.new(2, exclusive_station: 2)
    other_doc.insert(0, "x")
    set = ObservedSet.new(1, exclusive_station: 1)

    # Frame errors across receive and peek.
    refuse("InvalidFormat", limit: nil, required: nil) { doc.receive("".b) }
    refuse("InvalidFormat") { Rhapsode.peek("RH".b) }
    damaged = doc.snapshot.dup
    damaged.setbyte(-1, damaged.getbyte(-1) ^ 1)
    refuse("ChecksumMismatch") { doc.receive(damaged) }
    refuse("UnknownVersion") { doc.receive(envelope(2, 4, 1)) }
    refuse("UnknownVersion") { Rhapsode.peek(envelope(2, 4, 1)) }
    refuse("UnknownFamily") { doc.receive(envelope(1, 0x7f, 1)) }
    refuse("UnknownFamily") { Rhapsode.peek(envelope(1, 0x7f, 1)) }
    refuse("UnknownKind") { doc.receive(envelope(1, 4, 0x7f)) }
    refuse("UnknownKind") { Rhapsode.peek(envelope(1, 4, 0x7f)) }
    refuse("Unexpected") { doc.receive(doc.claim) }
    refuse("Unexpected") { doc.receive(set.snapshot) }

    # 28 MB claim ceiling on Text and collection frame ceiling on ObservedSet.
    refuse("InvalidFormat") { doc.changes_since("\0".b * CLAIM_MAX_BYTES) }
    assert_raises(ArgumentError) { doc.changes_since("\0".b * (CLAIM_MAX_BYTES + 1)) }
    refuse("InvalidFormat") { set.receive("\0".b * COLLECTION_FRAME_MAX_BYTES) }
    assert_raises(ArgumentError) { set.receive("\0".b * (COLLECTION_FRAME_MAX_BYTES + 1)) }

    # Text errors and structured fields.
    refuse("InvalidRange", start: 0, end: 2, length: 0, limit: nil) { doc.delete(0, 2) }
    refuse("LimitExceeded", limit: 4, required: 5, resource: nil) { doc.insert(0, "12345") }
    refuse("DocumentMismatch") { doc.receive(other_doc.snapshot) }

    p1 = Text.new(1, exclusive_station: 10)
    p2 = Text.new(1, exclusive_station: 20)
    c1 = p1.insert(0, "a")
    gap = p1.snapshot.dup
    gap.setbyte(38, 2)
    payload = gap.byteslice(0, gap.bytesize - 4)
    gap = payload + [Zlib.crc32(payload)].pack("N")
    refuse("HistoryGap", station: 10) { Text.restore(gap, exclusive_station: 2) }
    p2.receive(c1)
    anchored = p2.insert(1, "c")
    refuse("Premature", station: 20, counter: 1) { doc.receive(anchored) }

    dup_a = Text.new(1, exclusive_station: 30).insert(0, "a")
    dup_b = Text.new(1, exclusive_station: 30).insert(0, "b")
    doc.receive(dup_a)
    refuse("Conflict") { doc.receive(dup_b) }

    ahead = Text.new(1, exclusive_station: 1).insert(0, "z")
    refuse("WriterBehind", station: 1, held: 0, incoming: 1) { doc.receive(ahead) }

    # Collection errors across all 5 LimitExceeded resources plus scope/conflict/behind.
    s1 = ObservedSet.new(Scope.new(1, 0, 0), exclusive_station: 1)
    s2 = ObservedSet.new(Scope.new(2, 0, 0), exclusive_station: 2)
    refuse("ScopeMismatch", expected: s1.scope, received: s2.scope) { s1.receive(s2.snapshot) }

    ahead_set = ObservedSet.new(Scope.new(1, 0, 0), exclusive_station: 1).insert("x").change
    refuse("WriterBehind", station: 1, held: 0, incoming: 1) { s1.receive(ahead_set) }

    ca = ObservedMap.new(1, exclusive_station: 5).put("k", "a").change
    cb = ObservedMap.new(1, exclusive_station: 5).put("k", "b").change
    m = ObservedMap.new(1, exclusive_station: 6)
    m.receive(ca)
    refuse("Conflict", element: ElementId.new(m.scope, 5, 1)) { m.receive(cb) }

    [
      [:stations, { max_stations: 0 }],
      [:runs, { max_stations: 1, max_runs: 0 }],
      [:live, { max_stations: 1, max_runs: 1, max_live: 0 }],
      [:keys, { max_stations: 1, max_runs: 1, max_live: 1, max_keys: 0 }],
      [:versions, { max_stations: 1, max_runs: 1, max_live: 1, max_keys: 1, max_versions: 0 }]
    ].each do |resource, caps|
      bounded = ObservedMap.new(1, exclusive_station: 1, limits: CollectionLimits.new(**caps))
      refuse("LimitExceeded", resource:, limit: 0, required: 1) { bounded.put("k", "v") }
    end

    return if Gem.win_platform?

    # Manifest and DurableText errors plus 28 MB claim ceiling on DurableText.
    refuse("RosterSize") { Manifest.new(document: 1, quotas: {}, operation_limit: 4, max_retained: 8) }
    refuse("OperationLimit") { Manifest.new(document: 1, quotas: { 0 => 4 }, operation_limit: 1_000_001, max_retained: 8) }
    seed = Text.new(1, exclusive_station: 1)
    seed.insert(0, "abc")
    refuse("LimitExceeded", limit: 2, required: 3) do
      Manifest.new(document: 1, quotas: { 0 => 4, 1 => 4 }, operation_limit: 4, max_retained: 2, base: seed.snapshot)
    end
    refuse("DocumentMismatch") do
      Manifest.new(document: 2, quotas: { 0 => 4, 1 => 4 }, operation_limit: 4, max_retained: 8, base: seed.snapshot)
    end

    small = Manifest.new(document: 1, quotas: { 0 => 2, 1 => 1 }, operation_limit: 2, max_retained: 8)
    empty_dir = slot
    refuse("MissingCheckpoint") { DurableText.open(empty_dir, small, **OPTIONS) }
    refuse("OpenFailed") { DurableText.open("#{empty_dir}/missing", small, **OPTIONS) }
    refuse("NotEnrolled") { DurableText.create(empty_dir, small, exclusive_station: 9, max_checkpoint_bytes: 1 << 20) }

    dir = slot
    writer = closing DurableText.create(dir, small, **OPTIONS)
    refuse("AlreadyInitialized") { DurableText.create(dir, small, **OPTIONS) }
    other_manifest = Manifest.new(document: 1, quotas: { 0 => 3, 1 => 1 }, operation_limit: 2, max_retained: 8)
    refuse("ManifestMismatch") { DurableText.open(dir, other_manifest, **OPTIONS) }

    # 28 MB claim ceiling on DurableText#changes_since.
    refuse("InvalidFormat") { writer.changes_since("\0".b * CLAIM_MAX_BYTES) }
    assert_raises(ArgumentError) { writer.changes_since("\0".b * (CLAIM_MAX_BYTES + 1)) }

    v0 = writer.view_version
    refuse("ViewMismatch") { writer.insert(1, ViewVersion.new(2, 0, 0), 0, "a") }
    refuse("QuotaExhausted") { writer.insert(1, v0, 0, "abc") }

    stale = closing DurableText.open(dir, small, **OPTIONS)
    refuse("OutOfOrder") { writer.insert(2, v0, 0, "a") }
    writer.insert(1, v0, 0, "a")
    behind = closing DurableText.open(dir, small, **OPTIONS)
    refuse("Stale") { stale.insert(1, v0, 0, "a") }
    refuse("ViewChanged") { writer.insert(2, v0, 0, "b") }
    refuse("OperationReused") { writer.insert(1, v0, 0, "b") }
    writer.insert(2, writer.view_version, 1, "b")
    refuse("JournalFull") { writer.insert(3, writer.view_version, 2, "") }

    over_quota = Text.new(1, exclusive_station: 1).insert(0, "ab")
    refuse("QuotaExceeded") { writer.receive(over_quota) }
    unenrolled = Text.new(1, exclusive_station: 9).insert(0, "a")
    refuse("NotEnrolled") { writer.receive(unenrolled) }

    refuse("WriterBehind", station: 0, held: 1, incoming: 2) { behind.receive(writer.snapshot) }
    refuse("Inactive") { behind.insert(2, behind.view_version, 0, "") }

    File.rename("#{dir}/checkpoint", "#{dir}/moved")
    File.symlink("#{dir}/moved", "#{dir}/checkpoint")
    refuse("LoadFailed") { writer.reload }

    writer.close
    refuse("Closed") { writer.text }
  end

  def test_gc_compaction_and_repeated_refusal_soak
    skip "needs ps and Unix DurableText" if Gem.win_platform?
    script = <<~'RUBY'
      require "tmpdir"

      def rss_mib
        Integer(`ps -o rss= -p #{Process.pid}`) / 1_024
      end

      def open_fds
        Dir.children("/dev/fd").size
      end

      def compact_gc
        GC.start(full_mark: true, immediate_sweep: true)
        if GC.respond_to?(:verify_compaction_references)
          GC.verify_compaction_references(expand_heap: true, toward: :empty)
        end
      end

      def must_refuse(code, **fields)
        yield
      rescue Rhapsode::Error => e
        abort "expected #{code}, got #{e.code}" unless e.code == code
        fields.each do |name, expected|
          actual = e.public_send(name)
          abort "expected #{code}.#{name}=#{expected.inspect}, got #{actual.inspect}" unless actual == expected
        end
      else
        abort "expected #{code} refusal, but call returned normally"
      end

      Dir.mktmpdir("rhapsode-soak-") do |dir|
        text = Rhapsode::Text.new(1, exclusive_station: 1, max_retained: 64)
        reg = Rhapsode::MultiValueRegister.new(1, exclusive_station: 1)
        set = Rhapsode::ObservedSet.new(1, exclusive_station: 1)
        map = Rhapsode::ObservedMap.new(1, exclusive_station: 1)
        bounded_map = Rhapsode::ObservedMap.new(
          1, exclusive_station: 2,
          limits: Rhapsode::CollectionLimits.new(max_stations: 1, max_runs: 1, max_live: 1, max_keys: 1, max_versions: 0)
        )
        text_before = [text.snapshot, text.claim]
        bounded_before = [bounded_map.snapshot, bounded_map.claim]
        manifest = Rhapsode::Manifest.new(document: 1, quotas: { 0 => 10_000, 1 => 10_000 }, operation_limit: 500, max_retained: 20_000)
        durable = Rhapsode::DurableText.create(dir, manifest, exclusive_station: 0, max_checkpoint_bytes: 4 << 20)
        begin
          bad_frame = ("RHAP\x01\x04\x01".b + ("\x00".b * 64)).freeze
          other_set = Rhapsode::ObservedSet.new(2, exclusive_station: 3).snapshot
          op = 0

          run_rounds = lambda do |count|
            count.times do |i|
              k = "k#{i % 8}".b
              v = "v#{i}".b
              reg.assign(v)
              set.insert(k)
              map.put(k, v)
              snap = map.snapshot
              hdr = Rhapsode.peek(snap)
              abort "bad peek" unless hdr.family == :map && hdr.kind == :snapshot

              must_refuse("InvalidRange", start: 0, end: 5, length: 0) { text.delete(0, 5) }
              must_refuse("LimitExceeded", limit: 64, required: 65) { text.insert(0, "x" * 65) }
              must_refuse("ChecksumMismatch") { text.receive(bad_frame) }
              must_refuse("ScopeMismatch") { set.receive(other_set) }
              must_refuse("LimitExceeded", resource: :versions, limit: 0, required: 1) { bounded_map.put(k, v) }

              view = durable.view_version
              if (i % 10).zero?
                op += 1
                durable.insert(op, view, durable.length, "a")
              end
              must_refuse("ViewMismatch") { durable.insert(op + 1, Rhapsode::ViewVersion.new(2, 0, 0), 0, "b") }
              must_refuse("ChecksumMismatch") { durable.changes_since(bad_frame) }

              compact_gc if (i % 40).zero?
            end
            compact_gc
            [rss_mib, open_fds]
          end

          before_rss, before_fds = run_rounds.call(40)
          after_rss, after_fds = run_rounds.call(400)
          abort "RSS grew by #{after_rss - before_rss} MiB" if after_rss - before_rss > 24
          abort "FDs grew from #{before_fds} to #{after_fds}" if after_fds - before_fds > 4
          abort "text mutated under refusals" unless [text.snapshot, text.claim] == text_before
          abort "bounded_map mutated under refusals" unless [bounded_map.snapshot, bounded_map.claim] == bounded_before
          abort "durable mismatch: #{durable.length}" unless durable.length == 44
          abort "set keys mismatch" unless set.keys.size == 8
          abort "map keys mismatch" unless map.keys.size == 8
        ensure
          durable.close
        end
      end
    RUBY
    paths = $LOAD_PATH.map { |path| "-I#{path}" }
    assert system(RbConfig.ruby, *paths, "-rrhapsode", "-e", script)
  end

  def test_multi_encoding_strings_frozen_slices_and_astral_offsets
    # UTF-8, ASCII-8BIT (ASCII text + binary frames), UTF-16LE/BE, ISO-8859-1, and frozen slices.
    doc = Text.new(400, exclusive_station: 1)
    utf16le = "a🦀b".encode(Encoding::UTF_16LE)
    utf16be = "🌍c".encode(Encoding::UTF_16BE)
    latin1 = "caf\xE9".b.force_encoding(Encoding::ISO_8859_1)
    ascii_bin = "ok".b

    doc.insert(0, utf16le)
    doc.insert(doc.length, utf16be)
    assert_equal 5, doc.length
    assert_equal "a🦀b🌍c", doc.text
    assert_equal Encoding::UTF_8, doc.text.encoding

    # Astral scalar offsets: replace index 1..2 ("🦀") with frozen substring slice of UTF-16LE.
    frozen_slice = "x🦉y".encode(Encoding::UTF_16LE)[1, 1].freeze
    doc.replace(1, 2, frozen_slice)
    assert_equal "a🦉b🌍c", doc.text

    # Delete across astral scalar boundary (indices 2..4 removes "b🌍").
    doc.delete(2, 4)
    assert_equal "a🦉c", doc.text

    # Append ISO-8859-1 (transcodes cleanly to UTF-8 "café") and ASCII-only ASCII-8BIT.
    doc.insert(doc.length, latin1)
    doc.insert(doc.length, ascii_bin)
    assert_equal "a🦉ccaféok", doc.text

    # Invalid UTF-8 bytes and non-ASCII binary strings are rejected without mutating Text.
    before = doc.snapshot
    assert_raises(EncodingError) { doc.insert(0, "\xFF".dup.force_encoding(Encoding::UTF_8)) }
    assert_raises(EncodingError) { doc.insert(0, "\x80".b) }
    assert_equal before, doc.snapshot

    # Frozen binary slices (byteslice) work across restore, receive, changes_since, and peek.
    padded = ("\xAA\xAA".b + doc.snapshot + "\xBB".b).freeze
    sliced_snap = padded.byteslice(2, doc.snapshot.bytesize).freeze
    assert_equal :text, Rhapsode.peek(sliced_snap).family
    restored = Text.restore(sliced_snap, exclusive_station: 2)
    assert_equal "a🦉ccaféok", restored.text

    peer = Text.new(400, exclusive_station: 3)
    padded_clm = ("\x11".b + peer.claim + "\x22".b).freeze
    sliced_clm = padded_clm.byteslice(1, peer.claim.bytesize).freeze
    delta = doc.changes_since(sliced_clm)
    padded_chg = ("\x33".b + delta + "\x44".b).freeze
    sliced_chg = padded_chg.byteslice(1, delta.bytesize).freeze
    assert peer.receive(sliced_chg)
    assert_equal "a🦉ccaféok", peer.text

    return if Gem.win_platform?

    dir = slot
    manifest = Manifest.new(document: 401, quotas: { 0 => 64, 1 => 64 }, operation_limit: 16, max_retained: 128)
    writer = closing DurableText.create(dir, manifest, **OPTIONS)
    v0 = writer.view_version
    writer.insert(1, v0, 0, "a🦀b🌍c".encode(Encoding::UTF_16LE))
    assert_equal 5, writer.length
    assert_equal "a🦀b🌍c", writer.text

    v1 = writer.view_version
    writer.replace(2, v1, 1, 2, "🦉".encode(Encoding::UTF_16BE).freeze)
    assert_equal "a🦉b🌍c", writer.text

    # Exact replay with an equivalent UTF-8 string matches the UTF-16BE decision.
    assert_equal writer.receipt(2, v1, 1, 2, "🦉"), writer.replace(2, v1, 1, 2, "🦉")

    v2 = writer.view_version
    writer.insert(3, v2, writer.length, latin1.freeze)
    assert_equal "a🦉b🌍ccafé", writer.text

    v3 = writer.view_version
    assert_raises(EncodingError) do
      writer.insert(4, v3, 0, "\xFF".dup.force_encoding(Encoding::UTF_8))
    end
    assert_equal v3, writer.view_version
    assert_equal "a🦉b🌍ccafé", writer.text
  end
end
