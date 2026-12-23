# frozen_string_literal: true

# Replicated text, multi-value registers and observed sets.
module Rhapsode
  # A replication refusal. `code` is stable and shared with the other bindings.
  # The remaining readers are nil unless they describe that refusal.
  class Error < StandardError
    attr_reader :code, :resource, :required, :limit, :station, :counter, :held, :incoming,
                :start, :end, :length, :expected, :received, :element
  end

  # Coordinates of one independently replicated object.
  Identity = Data.define(:object, :domain, :generation)

  # One committed operation.
  ElementId = Data.define(:identity, :station, :counter)

  # Entry ceilings on retained state, accepted records or sync output.
  Limits = Data.define(:live_bindings, :context_stations, :context_exceptions) do
    def initialize(live_bindings: 16_384, context_stations: 1_024, context_exceptions: 65_536)
      super
      check
    end
  end

  # A local change for peers, and its event identities in edit order.
  Applied = Data.define(:change, :events)

  # The owner that accepted a frame, and whether it learned anything.
  ReceiveReceipt = Data.define(:identity, :changed) do
    alias_method :changed?, :changed
  end

  # An answer to a claim. `mode` is :delta or :full_state.
  SyncResponse = Data.define(:mode, :change)

  # One surviving register assignment.
  Version = Data.define(:element, :value)

  # `kind` is :empty, :one or :concurrent. Only :one has an element and a value.
  RegisterRead = Data.define(:kind, :versions, :element, :value)
end

require "rhapsode_rb"
