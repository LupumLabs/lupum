# frozen_string_literal: true

require_relative "lupum/version"
require_relative "lupum/wolfgang"
require_relative "lupum/attest"
require_relative "lupum/tabular"
require_relative "lupum/search"
require_relative "lupum/ops"
require_relative "lupum/client"

# Official Ruby SDK and offline engineering toolkit for the Lupum platform
# (https://lupum.io/, MIT OR Apache-2.0).
module Lupum
  # Base error class for all Lupum Ruby SDK errors.
  class Error < StandardError; end

  # Raised when an HTTP call to a Lupum gateway returns a non-2xx response.
  class ApiError < Error
    attr_reader :status, :body

    def initialize(status, message, body = nil)
      @status = status
      @body = body
      super("Lupum API HTTP #{status}: #{message}")
    end
  end
end
