# frozen_string_literal: true

require_relative "polisd/version"

# Pure-Ruby SDK for the Polis Daemon (polisd), LUPUM's local-first coordination
# wire protocol (`polis.local.v2`) and private Unix-socket client.
module Polisd
  # Base error class for all polisd wire and client failures.
  class Error < StandardError; end

  # Raised on local wire validation, framing, or canonical encoding errors.
  class ProtocolError < Error
    attr_reader :code

    def initialize(message, code: :unknown)
      @code = code.to_sym
      super(message)
    end
  end

  # Base class for transport delivery failures before confirmation.
  class DeliveryError < Error
    attr_reader :fault, :protocol_code, :io_kind

    def initialize(message, fault:, protocol_code: nil, io_kind: nil, not_taken: false)
      @fault = fault.to_sym
      @protocol_code = protocol_code&.to_sym
      @io_kind = io_kind&.to_sym
      @not_taken = not_taken ? true : false
      super(message)
    end

    def not_taken?
      @not_taken
    end

    def unanswered?
      !@not_taken
    end
  end

  # Request could not have been applied by the daemon; safe to abandon or reissue.
  class NotTakenError < DeliveryError
    def initialize(message = nil, fault:, protocol_code: nil, io_kind: nil)
      super(
        message || "request not taken: #{fault}",
        fault: fault,
        protocol_code: protocol_code,
        io_kind: io_kind,
        not_taken: true
      )
    end
  end

  # Complete delimited request may have reached the daemon.
  # Reconcile or retry only with the original Envelope and idempotency identity.
  class UnansweredError < DeliveryError
    def initialize(message = nil, fault:, protocol_code: nil, io_kind: nil)
      super(
        message || "outcome unknown: #{fault}",
        fault: fault,
        protocol_code: protocol_code,
        io_kind: io_kind,
        not_taken: false
      )
    end
  end

  # Raised when the peer returns a structured refusal.
  class RefusalError < Error
    attr_reader :refusal, :code, :text, :first, :state

    def initialize(refusal)
      @refusal = refusal
      @code = refusal.code
      @text = refusal.text
      @first = refusal.first
      @state = refusal.state
      super("the peer refused the request")
    end
  end
end

require_relative "polisd/wire"
require_relative "polisd/client"
