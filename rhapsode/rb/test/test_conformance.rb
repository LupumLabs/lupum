# frozen_string_literal: true

require_relative "helper"
require "json"

# Runs tests/fixtures/conformance.json, as Rust, Python and Node.js do.
class TestConformance < Minitest::Test
  include Helper

  SCRIPT, FRAMES = %w[conformance frames].map do |name|
    File.read(File.expand_path("../../tests/fixtures/#{name}.json", __dir__), encoding: "UTF-8")
  end
  STORED = JSON.parse(FRAMES).freeze
  KEYS = %w[on do args with is frame refused].freeze
  FIELDS = (Rhapsode::Error.public_instance_methods(false) - [:code]).freeze

  # A step did not show what it states. No other error passes for a noticed mistake.
  Mismatch = Class.new(StandardError)

  # What one scenario has made so far.
  class Stage
    include Minitest::Assertions
    include Rhapsode

    attr_accessor :assertions
    attr_reader :made

    def initialize(directory, defaults, frames)
      @directory, @defaults, @frames = directory, defaults, frames
      @replicas, @opened, @made, @assertions = {}, [], [], 0
    end

    # A step shows what it states: no more, no less.
    def check(step)
      agree step.keys - KEYS, []
      before = state if step["refused"]
      value, frame, refused = nil
      owner = @replicas[step["on"]]
      begin
        value, frame = perform(owner, step)
      rescue Rhapsode::Error => e
        refused = refusal(e, owner)
      end
      stated = step["frame"] && @frames.fetch(step["frame"])
      agree [value, refused, frame], [step["is"], step["refused"], stated]
      made << step["frame"] if frame
      agree state, before, "a refusal changed something" if before
    end

    # Closes every writer that was opened, displaced ones too.
    def close
      @opened.each(&:close)
    end

    private

    def agree(shown, stated, why = "#{shown.inspect}, not #{stated.inspect}")
      self.assertions += 1
      raise Mismatch, why unless shown.eql?(stated) # Because 1 == 1.0.
    end

    def refusal(error, owner)
      fields = FIELDS.to_h { |name| [name.name, plain(error.public_send(name), owner)] }.compact
      # The store's own error names its path.
      assert_nil error.cause
      refute_includes error.message, @directory
      fields.merge("code" => error.code)
    end

    # What a refusal must leave alone, here and on disk.
    def state
      stores = Dir.children(@directory).to_h { |name| [name, saved("#{@directory}/#{name}/checkpoint")] }.compact
      owners = @replicas.values.map do |owner|
        own = %i[view_version limits text].find { |name| owner.respond_to?(name) }
        [:snapshot, :claim, own].map { |name| held(owner, name) }
      end
      [owners, stores]
    end

    # Only a closed writer shows nothing.
    def held(owner, name)
      call(owner, name)
    rescue Rhapsode::Error => e
      e.code == "Closed" ? e.code : raise
    end

    def saved(checkpoint)
      File.binread(checkpoint)
    rescue Errno::ENOENT
      nil
    end

    # What the script would say of a value. Integers that JavaScript would round are
    # hexadecimal.
    def plain(value, owner = nil)
      case value
      when Integer then value < 1 << 53 ? value : format("%#x", value)
      when String
        # The script writes values and keys as text, but no collection may return them so.
        binary(value).encode("UTF-8", "ISO-8859-1")
      when Symbol then value.name
      when Array then value.map { |item| plain(item, owner) }
      when ElementId
        assert_equal owner.scope, value.scope
        [value.station, plain(value.counter)]
      when Read
        names = { empty: %i[kind], one: %i[kind element value], concurrent: %i[kind versions] }
        names.fetch(value.kind).map { |name| plain(value.public_send(name), owner) }
      when Data then value.to_h.values.map { |field| plain(field, owner) }
      else value
      end
    end

    def binary(bytes)
      assert_equal [true, Encoding::BINARY], [bytes.frozen?, bytes.encoding]
      bytes
    end

    # The value and the frame that a call returned.
    def call(owner, name, *, **)
      case result = owner.public_send(name, *, **)
      when Applied then [plain(result.events, owner), binary(result.change)]
      when String
        name.to_s == "text" ? [result, nil] : [nil, binary(result)]
      else [plain(result, owner), nil]
      end
    end

    def perform(owner, step)
      with = (step["with"] || {}).to_h { |name, value| [name.to_sym, option(name, value)] }
      case [step["do"], *step["args"]]
      in ["new", kind, id, station]
        parts = [*id].map { |part| Integer(part) }
        scope = id.is_a?(Array) ? Scope.new(*parts) : parts.first
        keep step, Rhapsode.const_get(kind).new(scope, exclusive_station: station, **with)
      in ["restore", kind, frame, station]
        keep step, Rhapsode.const_get(kind).restore(@frames.fetch(frame), exclusive_station: station, **with)
      in ["create" | "open" => start, store, station]
        stored = "stored" == with[:max_checkpoint_bytes]
        with[:max_checkpoint_bytes] = File.size(checkpoint(store)) if stored
        given = { **@defaults.transform_keys(&:to_sym), **with }
        options = { exclusive_station: station, max_checkpoint_bytes: given.delete(:max_checkpoint_bytes) }
        manifest = Manifest.new(**given, quotas: given[:quotas].to_h)
        @opened << DurableText.public_send(start, store(store), manifest, **options)
        keep step, @opened.last
      in ["same", *names]
        # Both must show their history. Two like refusals would prove nothing.
        one, other = names.map { |name| %i[snapshot claim].map { |show| @replicas.fetch(name).public_send(show) } }
        [one == other, nil]
      in ["borrow", scenario, frame] then [nil, [STORED.fetch(scenario).fetch(frame)].pack("H*")]
      in ["peek", frame] then [plain(Rhapsode.peek(@frames.fetch(frame))), nil]
      in ["each"] then [plain(owner.to_a, owner), nil]
      in ["forge", _, _] then [nil, @frames.fetch(step["frame"])] # The Rust runner forges it.
      in ["files", store] then [Dir.children(store(store)).sort, nil]
      in ["store", store] then [nil, File.binread(checkpoint(store))]
      in ["store", store, nil] then File.unlink(checkpoint(store)) && nil
      in ["store", store, frame] then File.binwrite(checkpoint(store), @frames.fetch(frame)) && nil
      in ["receive" | "changes_since" => name, frame] then call(owner, name, @frames.fetch(frame), **with)
      in ["apply_batch", edits]
        edits = edits.map { |kind, *item| [kind.to_sym, *item.map { |text| latin(text) }] }
        call(owner, "apply_batch", edits, **with)
      in ["has", key] then call(owner, "include?", latin(key))
      in [name, *args] if owner.is_a?(Text) || args.empty? then call(owner, name, *args, **with)
      in [name, operation, [_, _, _] => view, *edit]
        call(owner, name, operation, ViewVersion.new(*view.map { |part| Integer(part) }), *edit)
      in [name, *items] then call(owner, name, *items.map { |item| latin(item) })
      end
    end

    def keep(step, replica)
      @replicas[step["on"]] = replica
      nil
    end

    def option(name, value)
      case name
      when "limits" then CollectionLimits.new(**value.transform_keys(&:to_sym))
      when "base" then @frames.fetch(value)
      when "document" then Integer(value)
      else value
      end
    end

    def latin(text)
      text.encode("ISO-8859-1").b
    end

    def store(name)
      "#{@directory}/#{name}".tap { |path| FileUtils.mkdir_p(path, mode: 0o700) }
    end

    def checkpoint(name)
      "#{store(name)}/checkpoint"
    end
  end

  # The type of the owner or store that a step makes, if any.
  def makes(step)
    case step["do"]
    when "new", "restore" then step["args"].first
    when "create", "open", "files", "store" then "DurableText"
    end
  end

  # What each group holds. Counted in the text, so that no loop can pass over a step.
  def written
    group = nil
    SCRIPT.scan(/"(scenario|do)": "(\w+)/).map do |key, name|
      group = name if key == "scenario"
      [group, key == "scenario" ? key : name]
    end
  end

  def test_every_scenario_shows_what_it_states
    script = JSON.parse(SCRIPT)
    defaults, groups, scenarios, mistakes = script.values_at("defaults", "groups", "scenarios", "mistakes")
    ran, passed_over, failures = [], [], []
    [*scenarios, *mistakes].each do |scenario|
      name, steps = scenario.values_at("scenario", "steps")
      group = name[/\w+/]
      assert_empty steps.filter_map { |step| makes(step) } - [groups.fetch(group)], name
      unless Rhapsode.const_defined?(groups.fetch(group))
        passed_over.push([group, "scenario"], *steps.map { |step| [group, step["do"]] })
        next
      end
      ran << [group, "scenario"]
      frames = STORED.fetch(name).transform_values { |frame| [frame].pack("H*") }
      stage = Stage.new(slot, defaults, frames)
      steps.each_with_index do |step, index|
        ran << [group, step["do"]]
        wrong = mistakes.include?(scenario) && index == steps.size - 1
        stage.check(step)
        failures << "#{name}: not noticed" if wrong
      rescue Mismatch => e
        next if wrong
        break failures << "#{name}: #{step}: #{e.message}"
      end
      self.assertions += stage.assertions
      assert_equal frames.keys.sort, stage.made.uniq.sort, name if failures.empty?
    ensure
      stage&.close
    end
    assert_empty failures.join("\n")
    absent, here = written.partition { |group, _| group == "durable" && Gem.win_platform? }
    assert_equal [here.sort, absent.sort], [ran.sort, passed_over.sort]
  end
end
