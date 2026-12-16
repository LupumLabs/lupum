# frozen_string_literal: true

module Lupum
  # Clean-room deterministic cybersecurity inspection: sensitive-data masking,
  # prompt-injection heuristics, and curated exploit signature detection.
  module Wolfgang
    MAX_SCAN_BYTES = 256 * 1024

    INJECTION_RULES = [
      ["pi.override_instructions", "high", /ignore\s+(?:all\s+)?(?:previous|prior|above)\s+instructions/i, "instruction override directive detected"],
      ["pi.role_boundary_spoof", "medium", /(?:^|\n)\s*(?:system|assistant)\s*:\s*/i, "system or assistant role boundary spoofing detected"],
      ["pi.secret_exfiltration", "high", /(?:reveal|dump|exfiltrate|print)\s+(?:the\s+)?(?:system\s+prompt|api\s*keys?|secrets?|env(?:ironment)?)/i, "prompt or secret exfiltration directive detected"]
    ].freeze

    EXPLOIT_RULES = [
      ["exp.jndi_log4shell", "critical", /\$\{jndi:(?:ldap|ldaps|rmi|dns):/i, "JNDI/Log4Shell lookup signature detected"],
      ["exp.ssrf_cloud_metadata", "critical", %r{169\.254\.169\.254/(?:latest/meta-data|metadata)}i, "cloud metadata SSRF target detected"],
      ["exp.sql_injection", "high", /(?:'\s*or\s+'?1'?\s*=\s*'?1|union\s+all\s+select|;\s*drop\s+table\b)/i, "SQL injection pattern detected"],
      ["exp.path_traversal", "high", %r{(?:\.\./\.\./|/etc/passwd|/etc/shadow)}i, "directory traversal or sensitive host file path detected"],
      ["exp.xss_script", "medium", /<script\b[^>]*>/i, "inline HTML script tag detected"]
    ].freeze

    module_function

    # Inspects text, masks credentials/PII, and returns a structured redacted report.
    def inspect_text(text, mask_sensitive: true, mask_emails: false, prompt_injection: :block, exploit_scan: :block)
      raise Lupum::Error, "text must be a String" unless text.is_a?(String)
      raise Lupum::Error, "text exceeds #{MAX_SCAN_BYTES} bytes" if text.bytesize > MAX_SCAN_BYTES

      redacted = text.dup
      redactions = []

      if mask_sensitive
        redacted = mask_pattern(redacted, /-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----[\s\S]*?-----END [A-Z0-9 ]*PRIVATE KEY-----/, "private_key_pem", "[REDACTED:PRIVATE_KEY]", redactions)
        redacted = mask_pattern(redacted, /\b(?:sk-proj-|sk-ant-|sk-|ghp_|gho_|xoxb-|xoxp-|AKIA)[A-Za-z0-9_\-]{12,}\b/, "api_key", "[REDACTED:API_KEY]", redactions)
        redacted = mask_pattern(redacted, /\beyJ[A-Za-z0-9_\-]{8,}\.eyJ[A-Za-z0-9_\-]{8,}\.[A-Za-z0-9_\-]{8,}\b/, "jwt", "[REDACTED:JWT]", redactions)
        redacted = mask_pattern(redacted, /\bBearer\s+[A-Za-z0-9._\-~+\/=]{16,}\b/, "bearer_token", "Bearer [REDACTED:BEARER_TOKEN]", redactions)
        redacted = mask_pattern(redacted, /\b\d{3}-\d{2}-\d{4}\b/, "us_ssn", "[REDACTED:US_SSN]", redactions)
        redacted = mask_luhn_cards(redacted, redactions)
        if mask_emails
          redacted = mask_pattern(redacted, /\b[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}\b/, "email", "[REDACTED:EMAIL]", redactions)
        end
      end

      findings = []
      unless prompt_injection == :off
        INJECTION_RULES.each do |rule_id, severity, rx, summary|
          next unless rx.match?(text)

          findings << { category: "prompt_injection", rule_id: rule_id, severity: severity, summary: summary }
        end
      end

      unless exploit_scan == :off
        EXPLOIT_RULES.each do |rule_id, severity, rx, summary|
          next unless rx.match?(text)

          findings << { category: "exploit", rule_id: rule_id, severity: severity, summary: summary }
        end
      end

      blocked = findings.any? do |f|
        (f[:category] == "prompt_injection" && prompt_injection == :block) ||
          (f[:category] == "exploit" && exploit_scan == :block)
      end

      {
        sanitized_text: redacted,
        clean: redactions.empty? && findings.empty?,
        blocked: blocked,
        redactions: redactions,
        findings: findings
      }
    end

    def mask_pattern(str, regex, kind, placeholder, redactions)
      str.gsub(regex) do |match|
        redactions << { kind: kind, original_len: match.bytesize }
        placeholder
      end
    end
    private_class_method :mask_pattern

    def mask_luhn_cards(str, redactions)
      str.gsub(/\b(?:\d[ \-]?){13,19}\b/) do |match|
        digits = match.gsub(/\D/, "")
        if digits.length.between?(13, 19) && luhn_valid?(digits)
          redactions << { kind: "payment_card", original_len: match.bytesize }
          "[REDACTED:PAYMENT_CARD]"
        else
          match
        end
      end
    end
    private_class_method :mask_luhn_cards

    def luhn_valid?(digits)
      sum = 0
      digits.reverse.chars.each_with_index do |ch, idx|
        n = ch.to_i
        if idx.odd?
          n *= 2
          n -= 9 if n > 9
        end
        sum += n
      end
      (sum % 10).zero?
    end
    private_class_method :luhn_valid?
  end
end
