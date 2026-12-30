# frozen_string_literal: true

require "fileutils"
require "minitest/autorun"
require "rhapsode"
require "tmpdir"

# Set by `rake package`, whose run must not pick up a working tree.
if (home = ENV.fetch("RHAPSODE_GEM", nil))
  loaded = $LOADED_FEATURES.grep(/rhapsode(_rb)?\.[a-z]+\z/)
  stray = loaded.reject { |path| path.start_with?(File.realpath(home)) }
  abort "loaded outside the installed gem: #{stray}" unless loaded.size == 2 && stray.empty?
end

module Helper
  # A small manifest shared by stations 0 and 1.
  MANIFEST = Rhapsode::Manifest.new(document: (1 << 128) - 1, quotas: { 0 => 8, 1 => 8 },
                                    operation_limit: 10, max_retained: 16)
  OPTIONS = { exclusive_station: 0, max_checkpoint_bytes: 1 << 20 }.freeze

  # An edit of each collection, and one that undoes it.
  COLLECTIONS = {
    Rhapsode::MultiValueRegister => [[:assign, "x"], [:clear]],
    Rhapsode::ObservedSet => [[:insert, "x"], [:remove, "x"]],
    Rhapsode::ObservedMap => [[:put, "x", "v"], [:remove, "x"]]
  }.freeze

  # Runs `during` while the next receipt is built.
  module Interruption
    singleton_class.attr_accessor :pending

    def initialize(**)
      during, Interruption.pending = Interruption.pending, nil
      during&.call
      super
    end
  end
  [Rhapsode::ElementId, Rhapsode::Receipt].each { |record| record.prepend(Interruption) }

  def interrupting(during)
    Interruption.pending = during
    yield
  end

  # Runs `during` when the extension next looks up the named record class.
  def finding(name, during)
    found = Rhapsode.const_get(name)
    Rhapsode.send(:remove_const, name)
    Rhapsode.define_singleton_method(:const_missing) do |missing|
      missing == name or super(missing)
      const_set(name, found)
      during.call
      found
    end
    yield
  ensure
    Rhapsode.singleton_class.remove_method(:const_missing)
    Rhapsode.const_set(name, found) unless Rhapsode.const_defined?(name, false)
  end

  # A fresh directory for one durable writer, removed after the test.
  def slot
    Dir.mktmpdir("rhapsode-private-").tap { |path| (@slots ||= []) << path }
  end

  # A writer that is closed before its directory goes. A test may still drop it.
  def closing(writer)
    @writers ||= ObjectSpace::WeakMap.new
    @writers[writer] = true if writer.is_a?(Rhapsode::DurableText)
    writer
  end

  # Runs `work` in a forked child, beside any block in this process, and returns
  # what both did. The child must exit cleanly, or be killed if that is asked.
  def forked(work, killed: false)
    reader, writer = IO.pipe(binmode: true)
    child = fork do
      done = false
      reader.close
      writer.write(Marshal.dump(work.call))
      writer.close
      Process.kill(:KILL, Process.pid) if killed
      done = true
    rescue Exception => e
      warn e.full_message
    ensure
      exit!(done)
    end
    writer.close
    ours = yield if block_given?
    report = reader.read
    status = Process.wait2(child).last
    child = nil
    assert_equal killed ? [nil, 9] : [0, nil], [status.exitstatus, status.termsig], "child status"
    [Marshal.load(report), ours]
  ensure
    reader&.close
    if child
      Process.kill(:KILL, child)
      Process.wait(child)
    end
  end

  def teardown
    super
    GC.start if @slots # This closes the writers that a test has dropped.
    @writers&.each_key(&:close)
    @slots&.each { |path| FileUtils.remove_entry(path) }
  end

  def refuse(code, **fields)
    error = assert_raises(Rhapsode::Error) { yield }
    assert_equal code, error.code
    assert_equal fields, fields.to_h { |name, _| [name, error.public_send(name)] }
    error
  end
end
