# frozen_string_literal: true

# Replicated text, multi-value registers, observed sets and maps.
module Rhapsode
  # A replication refusal. `code` is stable and shared with the other bindings.
  # The remaining readers are nil unless they describe that refusal.
  class Error < StandardError
    attr_reader :code, :resource, :required, :limit, :station, :counter, :held, :incoming,
                :start, :end, :length, :expected, :received, :element
  end

  # Which object a register, set or map is a replica of. An Integer stands for the object of that
  # number in domain 0 and generation 0.
  Scope = Data.define(:object, :domain, :generation) do
    # The extension has `check`.
    def initialize(**)
      super
      check
    end
  end

  # What a frame says it is, as `Rhapsode.peek(frame)` reads it, to find the replica that it is for.
  # Nothing is verified. `family` is :register, :set, :map, :text or :records, and `kind` is :change,
  # :claim, :snapshot, :abridged_claim or :checkpoint. A text has no domain or generation. Its scope
  # has 0 for both, so route by `family` first.
  Header = Data.define(:family, :kind, :scope)

  # One committed event of a register, set or map.
  ElementId = Data.define(:scope, :station, :counter)

  # Ceilings on what a register, set or map retains. One that is left out has its default.
  CollectionLimits = Data.define(:max_live, :max_stations, :max_runs, :max_keys, :max_versions) do
    # The extension has `defaults` and `check`.
    def initialize(**given)
      super(**defaults, **given)
      check
    end
  end

  # What an application stored may be private, so a record shows only how much of it there is.
  module Redacted
    def inspect
      members = to_h.map do |name, value|
        shown = case value
                when String then "<#{value.bytesize} bytes>"
                when Array then "<#{value.size} #{name}>"
                when Hash then "<#{value.size} stations>"
                else value.inspect
                end
        "#{name}=#{shown}"
      end
      "#<data #{self.class} #{members.join(", ")}>"
    end
    alias to_s inspect

    # `pp` and irb would show every member otherwise.
    def pretty_print(printer) = printer.text(inspect)
  end
  private_constant :Redacted

  # A local change for peers, and the identity of each event in order, whichever edit made it.
  Applied = Data.define(:change, :events) { include Redacted }

  # What every station of a durable text agrees on before its first edit. Create and open each
  # checkpoint of the text with equal manifests. `quotas` holds how many characters each station
  # may insert, and `base` is a snapshot that all of them start from, or nil. An empty snapshot opens
  # the same checkpoints as nil does, but the two manifests are not `==`.
  Manifest = Data.define(:document, :quotas, :operation_limit, :max_retained, :base) do
    include Redacted

    # The extension has `check`.
    # It also has `own`, which copies the quotas and the base once their sizes are known to be in bounds.
    def initialize(quotas:, max_retained: Text::DEFAULT_MAX_RETAINED, base: nil, **)
      quotas, base = own(quotas, base)
      super(quotas:, max_retained:, base:, **)
      check
    end
  end

  # The writer and revision against which offsets were chosen.
  ViewVersion = Data.define(:document, :station, :revision) do
    def initialize(**)
      super
      check
    end
  end

  # One committed edit. `first_counter` is nil unless it inserted text.
  Receipt = Data.define(:operation, :station, :debit, :first_counter)

  # One surviving value of a register, or of a key of a map.
  Version = Data.define(:element, :value) { include Redacted }

  # What a register, or a key of a map, reads as. `kind` is :empty, :one or :concurrent, and
  # only :one has an element and a value.
  Read = Data.define(:kind, :versions, :element, :value) { include Redacted }

  # A half-open Unicode scalar deletion emitted sequentially by `receive_delta`.
  TextDelete = Data.define(:start, :end)

  # A Unicode scalar insertion emitted sequentially by `receive_delta`.
  TextInsert = Data.define(:offset, :text) { include Redacted }

  # Observable membership deltas emitted by `ObservedSet#receive_delta`.
  SetDelta = Data.define(:added, :removed) { include Redacted }

  # One key's post-merge observable change emitted by `ObservedMap#receive_delta`.
  MapKeyDelta = Data.define(:key, :change) { include Redacted }

  # Observable per-key deltas emitted by `ObservedMap#receive_delta`.
  MapDelta = Data.define(:changes) { include Redacted }

  # A 0-based LF-delimited `(line, column)` position in Unicode scalars.
  LineCol = Data.define(:line, :column)
end

require "rhapsode_rb"
