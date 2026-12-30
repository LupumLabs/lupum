# frozen_string_literal: true

require_relative "helper"
require "rbconfig"

class TestOwnership < Minitest::Test
  include Helper
  include Rhapsode

  OWNERS = [Text, *COLLECTIONS.keys].freeze

  def owners
    OWNERS.map { |owner| owner.new(1, exclusive_station: 1) }
  end

  # The file store is Unix only.
  def durable(directory = slot, start: :create)
    skip "no DurableText" if Gem.win_platform?
    closing DurableText.public_send(start, directory, MANIFEST, **OPTIONS)
  end

  def refuse_copies(owner)
    assert_raises(TypeError) { owner.dup }
    assert_raises(TypeError) { owner.clone }
    assert_raises(TypeError) { owner.clone(freeze: true) }
    assert_raises(TypeError) { Marshal.dump(owner) }
    name = owner.class.name
    assert_raises(TypeError) { Marshal.load("\x04\bo:#{(name.size + 5).chr}#{name}\0") }
    assert_raises(TypeError) { Class.new(owner.class) }
  end

  def test_a_writer_cannot_be_copied
    owners.each { |owner| refuse_copies(owner) }
  end

  def test_a_durable_writer_cannot_be_copied
    refuse_copies(durable)
    assert_raises(TypeError) { DurableText.new(slot, MANIFEST, **OPTIONS) }
  end

  # A fresh process, because making one owner could hide a leftover allocator.
  def test_only_constructors_make_a_writer
    script = <<~RUBY
      owners = %i[Text MultiValueRegister ObservedSet ObservedMap DurableText] & Rhapsode.constants
      owners.map { |name| Rhapsode.const_get(name) }.each do |owner|
        owner.allocate
        abort "allocated \#{owner}"
      rescue TypeError
        next
      end
    RUBY
    paths = $LOAD_PATH.map { |path| "-I#{path}" }
    assert system(RbConfig.ruby, *paths, "-rrhapsode", "-e", script)
  end

  # Finding a class runs Ruby code, which could construct another owner meanwhile.
  # A fresh process, because only the first owner of a class would look it up.
  def test_constructing_the_first_owner_looks_up_no_class
    script = <<~RUBY
      looked_up = []
      Object.singleton_class.prepend(Module.new { define_method(:const_get) { |*name| looked_up << name; super(*name) } })
      [Rhapsode::Text, Rhapsode::MultiValueRegister, Rhapsode::ObservedSet, Rhapsode::ObservedMap].each do |owner|
        owner.new(1, exclusive_station: 1)
      end
      if (directory = ARGV.first)
        manifest = Rhapsode::Manifest.new(**#{MANIFEST.to_h.inspect})
        Rhapsode::DurableText.create(directory, manifest, **#{OPTIONS.inspect}).close
      end
      abort looked_up.inspect unless looked_up.empty?
    RUBY
    paths = $LOAD_PATH.map { |path| "-I#{path}" }
    assert system(RbConfig.ruby, *paths, "-rrhapsode", "-e", script, *(slot unless Gem.win_platform?))
  end

  # Ruby drops a suspended fiber without returning to native code, so what that still held there would
  # never be freed. A fiber can suspend in the block, and in the constructor of a record. A fresh
  # process, whose memory shows nothing else.
  def test_an_abandoned_read_is_freed
    skip "needs ps" if Gem.win_platform?
    script = <<~'RUBY'
      suspended = false
      Rhapsode::ElementId.prepend(Module.new { define_method(:initialize) { |**all| Fiber.yield if suspended; super(**all) } })
      set, map = [Rhapsode::ObservedSet, Rhapsode::ObservedMap].map { |kind| kind.new(1, exclusive_station: 1) }
      reads = {
        set: -> { set.each.next }, map: -> { map.each.next }, item: -> { map.each { raise "yielded" } },
        get: -> { 32.times { |i| Fiber.new { map.get(i.to_s) }.resume } },
        versions: -> { 32.times { |i| Fiber.new { map.versions(i.to_s) }.resume } }
      }
      reads.each do |name, read|
        abandon = lambda do |rounds|
          rounds.each do |round|
            held = Array.new(32) { |i| "#{round} #{i}".ljust(4_000) }
            set.keys.each { |key| set.remove(key) }
            held.each_with_index { |bytes, i| set.insert(bytes) && map.put(i.to_s, bytes) }
            suspended = !%i[set map].include?(name)
            Fiber.new(&read).resume
            suspended = false
            GC.start if (round % 5).zero?
          end
          GC.start
          Integer(`ps -o rss= -p #{Process.pid}`) / 1_024
        end
        before = abandon.call(0...50)
        grown = abandon.call(50...550) - before
        abort "#{name} kept #{grown} of 61 MiB" if grown > 30
      end
    RUBY
    paths = $LOAD_PATH.map { |path| "-I#{path}" }
    assert system(RbConfig.ruby, *paths, "-rrhapsode", "-e", script)
  end

  # Dropping a fiber suspended while building an error, scope, or receipt must free every
  # native buffer and file descriptor held for that call.
  def test_an_abandoned_error_or_receipt_is_freed
    skip "needs ps and DurableText" if Gem.win_platform?
    script = <<~'RUBY'
      require "tmpdir"
      paused = nil
      {
        error: Rhapsode::Error,
        receipt: Rhapsode::Receipt,
        scope: Rhapsode::Scope
      }.each do |tag, klass|
        klass.prepend(Module.new { define_method(:initialize) { |*a, **kw| Fiber.yield if paused == tag; super(*a, **kw) } })
      end

      text = Rhapsode::Text.new(1, exclusive_station: 1, max_retained: 1)
      set = Rhapsode::ObservedSet.new(1, exclusive_station: 1, limits: Rhapsode::CollectionLimits.new(max_live: 0))
      big_frame = ("RHAP\x01\x04\x01".b + ("\x00".b * (1 << 20))).freeze
      big_text = ("a" * 262_144).freeze
      big_other = ("b" * 262_144).freeze
      big_batch = Array.new(64) { [:insert, ("k" * 4_096).b] }.freeze

      Dir.mktmpdir("rhapsode-leak-empty-") do |dir_empty|
        Dir.mktmpdir("rhapsode-leak-live-") do |dir_live|
          not_a_dir = "#{dir_empty}/regular-file"
          File.write(not_a_dir, "x")
          seed = Rhapsode::Text.new(1, exclusive_station: 2, max_retained: 64_000)
          seed.insert(0, "a" * 32_768)
          base = seed.snapshot
          manifest = Rhapsode::Manifest.new(document: 1, quotas: { 1 => 300_000, 2 => 0 }, operation_limit: 10, max_retained: 400_000, base:)
          writer = Rhapsode::DurableText.create(dir_live, manifest, exclusive_station: 1, max_checkpoint_bytes: 4 << 20)
          begin
            view = writer.view_version
            writer.insert(1, view, 0, big_text)

            cases = {
              text_receive_err: [:error, -> { text.receive(big_frame) }],
              text_insert_err: [:error, -> { text.insert(0, big_text) }],
              set_receive_err: [:error, -> { set.receive(big_frame) }],
              set_batch_scope: [:scope, -> { set.apply_batch(big_batch) }],
              set_batch_err: [:error, -> { set.apply_batch(big_batch) }],
              durable_open_err: [:error, -> { Rhapsode::DurableText.open(dir_empty, manifest, exclusive_station: 1, max_checkpoint_bytes: 4 << 20) }],
              durable_open_file_err: [:error, -> { Rhapsode::DurableText.open(not_a_dir, manifest, exclusive_station: 1, max_checkpoint_bytes: 4 << 20) }],
              durable_receipt_ok: [:receipt, -> { writer.receipt(1, view, 0, 0, big_text) }],
              durable_replay_ok: [:receipt, -> { writer.insert(1, view, 0, big_text) }],
              durable_edit_err: [:error, -> { writer.insert(1, view, 0, big_other) }]
            }
            cases.each do |name, (target, call)|
              run = lambda do |rounds|
                rounds.each do |round|
                  paused = target
                  fiber = Fiber.new(&call)
                  fiber.resume
                  abort "#{name} did not pause on #{target}" unless fiber.alive?
                  paused = nil
                  GC.start if (round % 10).zero?
                end
                GC.start
                [Integer(`ps -o rss= -p #{Process.pid}`) / 1_024, Dir.children("/dev/fd").size]
              end
              before_mb, before_fd = run.call(0...30)
              after_mb, after_fd = run.call(30...230)
              abort "#{name} leaked #{after_mb - before_mb} MiB" if after_mb - before_mb > 30
              abort "#{name} leaked #{after_fd - before_fd} fds" if after_fd - before_fd > 10
            end
          ensure
            writer.close
          end
        end
      end
    RUBY
    paths = $LOAD_PATH.map { |path| "-I#{path}" }
    assert system(RbConfig.ruby, *paths, "-rrhapsode", "-e", script)
  end

  def test_frozen_writers_only_read
    text, register, set, map = owners.each(&:freeze)
    collections = [register, set, map]
    edits = [
      -> { text.insert(0, "x") }, -> { text.delete(0, 0) }, -> { text.replace(0, 0, "x") },
      -> { register.assign("x") }, -> { register.clear }, -> { set.insert("x") }, -> { set.remove("x") },
      -> { map.put("x", "y") }, -> { map.remove("x") },
      *[text, *collections].map { |owner| -> { owner.receive(owner.snapshot) } },
      *collections.flat_map { |o| [-> { o.apply_batch([]) }, -> { o.set_limits(max_live: 1) }] }
    ]
    edits.each { |edit| assert_raises(FrozenError, &edit) }
    [text, *collections].each { |owner| owner.changes_since(owner.claim) }
    # Whatever else is wrong with an edit, the writer comes first.
    full = COLLECTIONS.map do |kind, (edit, _)|
      [kind.new(1, exclusive_station: 1, limits: CollectionLimits.new(max_live: 0)).freeze, edit]
    end
    edits = [
      -> { text.insert(9, "x") }, *full.map { |owner, edit| -> { owner.public_send(*edit) } },
      *[text, *full.map(&:first)].flat_map { |owner| [-> { owner.receive("no frame") }, -> { owner.receive(nil) }] }
    ]
    edits.each { |edit| assert_raises(FrozenError, &edit) }
    assert_equal [0, :empty, [], []], [text.length, register.read.kind, set.keys, map.keys]
  end

  def test_a_frozen_durable_writer_only_reads_and_closes
    writer = durable
    view = writer.view_version
    accepted = writer.insert(1, view, 0, "x")
    writer.freeze
    [
      -> { writer.insert(1, view, 0, "x") }, -> { writer.delete(2, view, 0, 0) },
      -> { writer.replace(2, view, 0, 0, "x") }, -> { writer.receive(writer.snapshot) },
      -> { writer.reload }, -> { writer.changes_since(writer.claim) }
    ].each { |edit| assert_raises(FrozenError, &edit) }
    assert_equal ["x", accepted], [writer.text, writer.receipt(1, view, 0, 0, "x")]
    writer.close
    assert_predicate writer, :closed?
  end

  # The arguments of an edit are read before the writer is checked.
  def test_a_writer_frozen_by_code_that_an_edit_runs_is_not_edited
    COLLECTIONS.each do |kind, edits|
      writer = kind.new(1, exclusive_station: 1)
      before = writer.snapshot
      assert_raises(FrozenError) do
        finding(:Scope, -> { writer.freeze }) { writer.apply_batch(edits) }
      end
      assert_equal before, writer.snapshot
    end
  end

  # So none can freeze the writer meanwhile, or lose the answer.
  def test_a_collection_that_receives_runs_no_ruby_code
    COLLECTIONS.each do |kind, (edit, _)|
      change = kind.new(1, exclusive_station: 2).public_send(*edit).change
      writer, called = kind.new(1, exclusive_station: 1), []
      trace = TracePoint.new(:call, :c_call) { |call| called << call.method_id }
      assert_equal [true, false], (trace.enable { [writer.receive(change), writer.receive(change)] })
      assert_equal %i[receive receive], called
    end
  end

  def test_code_run_by_a_refusal_may_use_the_replica
    COLLECTIONS.each do |kind, (edit, _)|
      full = kind.new(1, exclusive_station: 1, limits: CollectionLimits.new(max_live: 0))
      writer, other = kind.new(1, exclusive_station: 1), kind.new(2, exclusive_station: 2)
      writer.public_send(*edit)
      {
        -> { full.public_send(*edit) } => "LimitExceeded", -> { full.receive(writer.snapshot) } => "WriterBehind",
        -> { writer.set_limits(max_live: 0) } => "LimitExceeded",
        -> { writer.receive(other.snapshot) } => "ScopeMismatch",
        -> { writer.changes_since(other.claim) } => "ScopeMismatch"
      }.each do |call, code|
        nested = nil
        use = -> { nested = [full, writer].map { |owner| owner.apply_batch([]).events } }
        refuse(code) { finding(:Error, use, &call) }
        assert_equal [[], []], nested
      end
    end
  end

  def test_a_durable_writer_frozen_by_code_that_an_edit_runs_commits_nothing
    directory = slot
    durable(directory).close
    stored = File.binread("#{directory}/checkpoint")
    { insert: [0, "x"], delete: [0, 0], replace: [0, 0, "x"] }.each do |edit, arguments|
      writer = durable(directory, start: :open)
      view = writer.view_version
      assert_raises(FrozenError) do
        finding(:ViewVersion, -> { writer.freeze }) { writer.public_send(edit, 1, view, *arguments) }
      end
      assert_equal stored, File.binread("#{directory}/checkpoint")
      assert_equal [view, "", nil], [writer.view_version, writer.text, writer.receipt(1, view, 0, 0, "x")]
    end
    # The same code may also close the writer or edit it first.
    writer = durable(directory, start: :open)
    view = writer.view_version
    inner = -> { writer.insert(1, view, 0, "inner") }
    refuse("OperationReused") { finding(:ViewVersion, inner) { writer.insert(1, view, 0, "x") } }
    refuse("Closed") { finding(:ViewVersion, -> { writer.close }) { writer.insert(2, view, 0, "x") } }
    assert_equal "inner", durable(directory, start: :open).text
  end

  def test_a_durable_start_ignores_path_mutation_during_manifest_lookup
    skip "no DurableText" if Gem.win_platform?
    original, redirected = slot, slot
    path = original.dup
    created = finding(:Manifest, -> { path.replace(redirected) }) do
      closing DurableText.create(path, MANIFEST, **OPTIONS)
    end
    created.close
    assert_equal [true, []], [File.file?("#{original}/checkpoint"), Dir.children(redirected)]

    path = original.dup
    reopened = finding(:Manifest, -> { path.replace("a" * 5_000) }) do
      closing DurableText.open(path, MANIFEST, **OPTIONS)
    end
    assert_equal 0, reopened.view_version.revision
    reopened.close

    # Changing Encoding.default_internal during Manifest lookup must not change the OS path bytes.
    base = slot
    raw_dir = "#{base}/caf\xC3\xA9".b
    Dir.mkdir(raw_dir)
    latin_path = raw_dir.dup.force_encoding(Encoding::ISO_8859_1).freeze
    saved_internal = Encoding.default_internal
    begin
      Encoding.default_internal = nil
      writer = finding(:Manifest, -> { Encoding.default_internal = Encoding::UTF_8 }) do
        closing DurableText.create(latin_path, MANIFEST, **OPTIONS)
      end
      writer.close
      assert File.file?("#{raw_dir}/checkpoint".b)
    ensure
      Encoding.default_internal = saved_internal
    end
  end

  def test_callbacks_cannot_mutate_committed_collection_or_durable_inputs
    # Collection single edits and nested batch rows must be snapshotted before Scope lookup.
    reg = MultiValueRegister.new(1, exclusive_station: 1)
    val = +"orig"
    finding(:Scope, -> { val.replace("mutated") }) { reg.assign(val) }
    assert_equal "orig".b, reg.read.value

    set = ObservedSet.new(1, exclusive_station: 1)
    k = +"keep"
    row = [:insert, k]
    batch = [row]
    saw_snapshot_row = false
    saw_snapshot_outer = false
    expected_row = [:insert, "keep".b].freeze
    expected_outer = [expected_row].freeze
    tamper = lambda do
      k.replace("bad")
      row.replace([:insert, "evil"])
      batch.clear
      ObjectSpace.each_object(Array) do |ary|
        if ary == expected_row && !ary.equal?(row) && !ary.equal?(expected_row)
          saw_snapshot_row = true
          assert_raises(FrozenError) { ary.replace([:insert, "tampered"]) }
        elsif ary == expected_outer && !ary.equal?(batch) && !ary.equal?(expected_outer)
          saw_snapshot_outer = true
          assert_raises(FrozenError) { ary.clear }
        end
      end
    end
    finding(:Scope, tamper) { set.apply_batch(batch) }
    assert saw_snapshot_row && saw_snapshot_outer
    assert_equal ["keep".b], set.keys

    map = ObservedMap.new(1, exclusive_station: 1)
    mk, mv = +"k1", +"v1"
    finding(:Scope, -> { mk.replace("k2"); mv.replace("v2") }) { map.put(mk, mv) }
    assert_equal [["k1".b], "v1".b], [map.keys, map.get("k1").value]

    # Durable replacement text must be snapshotted before ViewVersion lookup so exact replay matches.
    unless Gem.win_platform?
      writer = durable
      view = writer.view_version
      text = +"hello"
      receipt = finding(:ViewVersion, -> { text.replace("tampered") }) do
        writer.insert(1, view, 0, text)
      end
      assert_equal "hello", writer.text
      assert_equal receipt, writer.insert(1, view, 0, "hello")
      refuse("OperationReused") { writer.insert(1, view, 0, "tampered") }

      lookup_text = +"hello"
      found = finding(:ViewVersion, -> { lookup_text.replace("tampered") }) do
        writer.receipt(1, view, 0, 0, lookup_text)
      end
      assert_equal receipt, found
    end
  end

  def test_records_and_frames_are_shareable_but_writers_are_not
    text, register, set, map = owners
    register_receipt = register.assign("x")
    records = [text.insert(0, "x"), register_receipt, register.read, set.insert("x"), set.changes_since(set.claim),
               set.limits, map.put("x", "y"), map.get("x"), map.versions("x").first]
    records.each { |record| assert Ractor.shareable?(record), record.class }
    [text, register, set, map].each do |owner|
      assert_raises(Ractor::Error) { Ractor.make_shareable(owner) }
      refute_predicate owner, :frozen?
    end
  end

  def test_durable_records_and_frames_are_shareable_but_the_writer_is_not
    writer = durable
    view = writer.view_version
    [view, writer.insert(1, view, 0, "x"), writer.snapshot, writer.claim].each do |record|
      assert Ractor.shareable?(record), record.class
    end
    assert_raises(Ractor::Error) { Ractor.make_shareable(writer) }
    refute_predicate writer, :frozen?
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

  def test_other_ractors_cannot_open_a_durable_writer
    experimental, Warning[:experimental] = Warning[:experimental], false
    writer, directory = durable, slot
    refusal = Ractor.new(directory, MANIFEST, OPTIONS) do |path, manifest, options|
      Rhapsode::DurableText.create(path, manifest, **options)
    rescue StandardError => e
      e.class
    end
    assert_equal Ractor::UnsafeError, refusal.value
    assert_empty Dir.children(directory)
    assert_raises(TypeError) { Ractor.new(writer) { |copy| copy } }
    assert_equal 1, writer.insert(1, writer.view_version, 0, "kept").first_counter
  ensure
    Warning[:experimental] = experimental
  end

  # Commits the next free operation, however often another handle wins.
  def commit(writer, text)
    decided = writer.view_version.revision
    writer.insert(decided + 1, writer.view_version, 0, text)
  rescue Error => e
    raise unless e.code == "Stale"

    writer.reload
    retry
  end

  # `fork` copies the handle, but both copies answer to one checkpoint.
  def test_a_forked_handle_never_repeats_an_identity
    directory = slot
    writer = durable(directory)
    view = writer.view_version
    work = lambda do
      edits = [writer.insert(1, view, 0, "c"), *Array.new(2) { commit(writer, "c") }]
      writer.close
      edits
    end
    theirs, = forked(work)
    # The child won with the parent's own next request, so the parent is stale.
    refuse("Stale") { writer.insert(1, view, 0, "c") }
    refuse("Inactive") { writer.insert(1, view, 0, "p") }
    writer.reload
    refuse("OperationReused") { writer.insert(1, view, 0, "p") }
    assert_equal theirs.first, writer.insert(1, view, 0, "c")
    ours = Array.new(2) { commit(writer, "p") }
    assert_equal (1..5).to_a, [*theirs, *ours].map(&:first_counter)
    assert_equal "ppccc", durable(directory, start: :open).text
  end

  def test_racing_handles_and_processes_never_share_an_identity
    directory = slot
    writer = durable(directory)
    theirs, ours = forked(-> { Array.new(3) { commit(writer, "c").first_counter } }) do
      threads = [writer, durable(directory, start: :open)].map do |handle|
        Thread.new { Array.new(2) { commit(handle, "p").first_counter } }
      end
      threads.flat_map(&:value)
    end
    assert_equal (1..7).to_a, [*theirs, *ours].sort
    assert_equal 7, durable(directory, start: :open).text.length
  end

  def test_threads_can_share_a_durable_writer
    writer = durable
    view = writer.view_version
    threads = Array.new(4) { Thread.new { writer.insert(1, view, 0, "once") } }
    assert_equal 1, threads.map(&:value).uniq.size
    assert_equal ["once", 1], [writer.text, writer.view_version.revision]
    threads = Array.new(4) { Thread.new { writer.close || writer.closed? } }
    assert threads.all?(&:value)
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
      assert_equal true, peer.receive(set.changes_since(peer.claim))
      assert_includes peer.keys, error.name
    end
    # A failed allocation is reported as it is for a text.
    refuse("ChangeUnavailable") { interrupting(-> { raise NoMemoryError }) { set.insert("last") } }
    assert_equal true, peer.receive(set.changes_since(peer.claim))
    assert_includes peer.keys, "last"
    assert_equal set.snapshot, peer.snapshot
  end

  # Large identities and receipts give Ruby many chances to switch threads.
  def test_threads_can_share_a_replica
    set = ObservedSet.new((1 << 128) - 1, exclusive_station: 1)
    # Each insertion is an event. The removal of what its own batch inserted is none.
    batch = [[:insert, "x"], [:remove, "x"]] * 400
    threads = Array.new(4) do
      Thread.new { Array.new(20) { set.apply_batch(batch).events.map(&:counter) } }
    end
    threads << Thread.new { 2_000.times { [set.scope, set.additions("x"), set.size] } }
    counters = threads.first(4).flat_map(&:value).flatten
    threads.last.join
    assert_equal (1..(4 * 20 * 400)).to_a, counters.sort
  end

  def test_owners_and_records_survive_collection_and_compaction
    text, register, set, map = owners
    records = nil
    stress, GC.stress = GC.stress, true
    begin
      text.insert(0, "é🐺")
      records = [register.assign("v"), map.put("k", "v"), set.apply_batch([[:insert, "a"], [:insert, "b"]])]
      refuse("LimitExceeded") { set.set_limits(max_live: 1) }
    ensure
      GC.stress = stress
    end
    GC.verify_compaction_references(expand_heap: true, toward: :empty)
    assert_equal "é🐺", text.text
    assert_equal [register.read, map.get("k")].map(&:element), records.first(2).map { |applied| applied.events.first }
    assert_equal %w[v v], [register.read.value, map.versions("k").first.value]
    assert_equal set.additions("a") + set.additions("b"), records.last.events
    assert_equal %w[a b], ObservedSet.restore(set.snapshot, exclusive_station: 2).keys
  end

  def test_a_durable_writer_survives_collection_and_compaction
    directory = slot
    writer = view = accepted = nil
    stress, GC.stress = GC.stress, true
    begin
      writer = durable(directory)
      view = writer.view_version
      accepted = writer.insert(1, view, 0, "é🐺")
      refuse("JournalFull") { DurableText.create(slot, MANIFEST.with(operation_limit: 0), **OPTIONS).delete(1, view, 0, 0) }
    ensure
      GC.stress = stress
    end
    GC.verify_compaction_references(expand_heap: true, toward: :empty)
    assert_equal accepted, writer.receipt(1, view, 0, 0, "é🐺")
    # An unclosed writer gives its descriptor back when it is collected.
    descriptors = -> { Dir.children("/dev/fd").size }
    before = descriptors.call
    20.times { durable(directory, start: :open) }
    GC.start
    assert_operator descriptors.call, :<, before + 10
  end
end
