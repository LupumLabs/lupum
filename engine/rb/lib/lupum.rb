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

  # Raised when an SSE stream response violates framing, content-type, or size bounds.
  class StreamError < Error; end

  # Raised when an HTTP call to a Lupum gateway returns a non-2xx response.
  class ApiError < Error
    MAX_DIAGNOSTIC_CHARS = 200
    SPOOR_CONFIDENTIALITIES = %w[public internal confidential restricted].freeze
    SPOOR_INTEGRITIES = %w[trusted untrusted].freeze
    MAX_SPOOR_SOURCES = 128
    private_constant :SPOOR_CONFIDENTIALITIES, :SPOOR_INTEGRITIES, :MAX_SPOOR_SOURCES

    attr_reader :status, :body, :error_code, :detail, :retryable, :request_id, :conflict, :budget, :wolfgang, :spoor_trail

    def initialize(status, message, body = nil, request_id: nil, redact_secret: nil)
      @status = status
      @body = body
      parsed = parse_error_body(body)
      @error_code = sanitize_field(parsed["error"], 64, redact_secret)
      @detail = sanitize_field(parsed["detail"], MAX_DIAGNOSTIC_CHARS, redact_secret)
      @retryable = parsed["retryable"] == true
      @request_id = sanitize_field(parsed["request_id"] || request_id, 64, redact_secret)
      @conflict = parsed["conflict"]
      @budget = parsed["budget"]
      @wolfgang = parsed["wolfgang"]
      @spoor_trail = sanitize_spoor_trail(parsed["spoor_trail"])
      summary = if @detail && @error_code
                  "#{@error_code}: #{@detail}"
                elsif @detail
                  @detail
                else
                  sanitize_field(message, MAX_DIAGNOSTIC_CHARS, redact_secret) || "request failed"
                end
      req_suffix = @request_id ? " [req=#{@request_id}]" : ""
      super("Lupum API HTTP #{status}#{req_suffix}: #{summary}")
    end

    def spoor_flow_denied?
      @error_code == "spoor_flow_denied"
    end

    private

    def sanitize_spoor_trail(raw)
      return nil unless raw.is_a?(Hash) && raw.length == 3
      return nil unless raw.key?("confidentiality") && raw.key?("integrity") && raw.key?("sources")

      conf = raw["confidentiality"]
      integ = raw["integrity"]
      return nil unless conf.is_a?(String) && SPOOR_CONFIDENTIALITIES.include?(conf)
      return nil unless integ.is_a?(String) && SPOOR_INTEGRITIES.include?(integ)

      raw_sources = raw["sources"]
      return nil unless raw_sources.is_a?(Array) && raw_sources.length <= MAX_SPOOR_SOURCES

      sources = []
      raw_sources.each do |entry|
        return nil unless entry.is_a?(Integer) && entry >= 0 && entry < MAX_SPOOR_SOURCES

        sources << entry
      end
      {
        "confidentiality" => conf.dup.freeze,
        "integrity" => integ.dup.freeze,
        "sources" => sources.uniq.sort.freeze
      }.freeze
    end

    def sanitize_field(value, limit, redact_secret)
      return nil if value.nil?

      utf8 = value.to_s.dup.force_encoding(Encoding::UTF_8).scrub("?")
      cleaned = utf8.gsub(/[\x00-\x1f\x7f]/, " ").strip
      return nil if cleaned.empty?

      if redact_secret && !redact_secret.to_s.empty?
        secret_utf8 = redact_secret.to_s.dup.force_encoding(Encoding::UTF_8).scrub("?")
        cleaned = cleaned.gsub(secret_utf8, "[REDACTED]") unless secret_utf8.empty?
      end
      scan_slice = cleaned.bytesize > Lupum::Wolfgang::MAX_SCAN_BYTES ? cleaned.byteslice(0, Lupum::Wolfgang::MAX_SCAN_BYTES).scrub("?") : cleaned
      masked = Lupum::Wolfgang.inspect_text(scan_slice, mask_sensitive: true, prompt_injection: :off, exploit_scan: :off)[:sanitized_text]
      masked = redact_unterminated_private_key_pem(masked)
      masked.length > limit ? "#{masked[0, limit]}..." : masked
    end

    def redact_unterminated_private_key_pem(text)
      offset = 0
      while (start_idx = text.index("-----BEGIN ", offset))
        end_hdr = text.index("-----", start_idx + 11)
        if end_hdr.nil?
          return "#{text[0, start_idx]}[REDACTED:PRIVATE_KEY]" if text[start_idx..].upcase.include?("PRIVATE KEY")

          break
        end
        return "#{text[0, start_idx]}[REDACTED:PRIVATE_KEY]" if text[(start_idx + 11)...end_hdr].upcase.include?("PRIVATE KEY")

        # Resume unconditionally at `end_hdr` (which is strictly > `start_idx + 10`) so
        # overlapping or extra-dash-prefixed `-----BEGIN ` markers can never be skipped.
        offset = end_hdr
      end
      text
    end

    def parse_error_body(raw)
      return {} if raw.nil?

      utf8 = raw.to_s.dup.force_encoding(Encoding::UTF_8).scrub("?")
      return {} if utf8.strip.empty?

      data = JSON.parse(utf8)
      data.is_a?(Hash) ? data : {}
    rescue JSON::ParserError, EncodingError, ArgumentError
      {}
    end
  end
end
