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

    TOKEN_CHARACTER = "[A-Za-z0-9_\\-]"
    JWT_PARTS = "eyJ#{TOKEN_CHARACTER}{8,}\\.eyJ#{TOKEN_CHARACTER}{8,}\\.#{TOKEN_CHARACTER}{8,}\\b".freeze
    # Checks the parts that follow once for each first part, not again at every `eyJ` inside it.
    JWT_AHEAD = "(?<!#{TOKEN_CHARACTER})(?=(?>#{TOKEN_CHARACTER}{11,})\\.eyJ(?>#{TOKEN_CHARACTER}{8,})" \
                "\\.#{TOKEN_CHARACTER}{8,}\\b)#{TOKEN_CHARACTER}*?".freeze

    # What is masked, most sensitive first: where matches overlap, the first listed names the mask.
    # A private key cut off before its end (group 1) runs to the end of the text. Cards and emails
    # have no pattern here: `luhn_card_spans`, `printed_card_spans`, and `email_spans` find them.
    KINDS = [
      ["private_key_pem", "PRIVATE_KEY",
       /-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----(?:[\s\S]*?-----END [A-Z0-9 ]*PRIVATE KEY-----|([\s\S]*))/],
      ["api_key", "API_KEY", /\b(?:sk-proj-|sk-ant-|sk-|ghp_|gho_|xoxb-|xoxp-|AKIA)[A-Za-z0-9_\-]{12,}\b/],
      ["jwt", "JWT", /#{JWT_AHEAD}\K\b#{JWT_PARTS}/],
      ["bearer_token", "BEARER_TOKEN", /\bBearer\s+\K[A-Za-z0-9._\-~+\/=]{16,}\b/],
      ["us_ssn", "US_SSN", /\b\d{3}-\d{2}-\d{4}\b/],
      ["payment_card", "PAYMENT_CARD", nil],
      ["email", "EMAIL", nil]
    ].freeze
    CARD = 5
    EMAIL = 6

    # Digit groups joined by single spaces or hyphens.
    DIGIT_GROUPS = /\b\d+(?:[ \-]\d+)*\b/.freeze
    EMAIL_CHARACTERS = /[A-Za-z0-9._%+\-@]+/.freeze
    EMAIL_DOMAIN = /\A[A-Za-z0-9.\-]+\.[A-Za-z]{2,}\b/.freeze

    # Inspects text, masks credentials/PII, and returns a structured redacted report.
    def inspect_text(text, mask_sensitive: true, mask_emails: false, prompt_injection: :block, exploit_scan: :block)
      raise Lupum::Error, "text must be a String" unless text.is_a?(String)
      raise Lupum::Error, "text exceeds #{MAX_SCAN_BYTES} bytes" if text.bytesize > MAX_SCAN_BYTES

      redacted = text.dup
      redactions = []

      if mask_sensitive
        redacted = mask_matches(redacted, mask_emails, redactions)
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

    # Finds every match before masking any, so masking one cannot cut another short.
    def mask_matches(str, mask_emails, redactions)
      bytes = str.b
      masked = String.new
      at = 0
      merged_spans(str, mask_emails).each do |first, last, kind|
        redactions << { kind: KINDS[kind][0], original_len: last - first }
        masked << bytes[at...first] << "[REDACTED:#{KINDS[kind][1]}]"
        at = last
      end
      (masked << bytes[at..-1]).force_encoding(str.encoding)
    end
    private_class_method :mask_matches

    # Byte spans of every match with the index of its kind, overlapping ones joined.
    def merged_spans(str, mask_emails)
      spans = []
      # Keys and SSNs are sought in what the kinds before them leave, and in the whole text, so one
      # inside a longer token does not leave the rest of it visible. There, the openings of private
      # keys are blanked: a token that runs into one must not hide it.
      whole = str.gsub("-----BEGIN ") { |match| "\0" * match.bytesize }
      rest = str
      KINDS.each_with_index do |(_, _, regex), kind|
        next unless regex

        [rest, whole].uniq.each do |text|
          each_match(text, regex) { |_, first, last| spans << [first, last, kind] }
        end
        # A cut-off key stays in place, so a token that runs into it is still found.
        rest = rest.gsub(regex) { |match| Regexp.last_match[1] ? match : "\0" * match.bytesize }
      end
      # Cards are sought in the whole text, so a key or an SSN cannot hide part of one it overlaps,
      # and in what is left, so it does not lend its digits to a loosely grouped card beside it.
      spans += luhn_card_spans(rest) + printed_card_spans(str)
      spans += luhn_card_spans(str) unless rest == str
      spans += email_spans(str) if mask_emails
      spans.sort.each_with_object([]) do |(first, last, kind), out|
        if out.any? && first < out.last[1]
          out.last[1] = [out.last[1], last].max
          out.last[2] = [out.last[2], kind].min
        else
          out << [first, last, kind]
        end
      end
    end
    private_class_method :merged_spans

    # Yields each match and its byte span, in constant time per match whatever the text's encoding.
    def each_match(str, regex)
      str.scan(regex) do
        match = Regexp.last_match
        last = str.bytesize - match.post_match.bytesize
        yield match, last - match[0].bytesize, last
      end
    end
    private_class_method :each_match

    # Any 13 to 19 digits that pass Luhn, however grouped.
    def luhn_card_spans(str)
      spans = []
      each_match(str, /\b(?:\d[ \-]?){13,19}\b/) do |match, first, last|
        last -= 1 if match[0].end_with?(" ", "-")
        spans << [first, last, CARD] if luhn_valid?(match[0].delete("^0-9"))
      end
      spans
    end
    private_class_method :luhn_card_spans

    # Cards laid out as printed wherever they sit in a run of digit groups, so an expiry date or
    # another number beside a card does not hide it.
    def printed_card_spans(str)
      spans = []
      each_match(str, DIGIT_GROUPS) do |match, start, _|
        groups = match[0].split(/[ \-]/)
        groups.each_index do |i|
          count = [5, 4, 3, 1].find { |n| i + n <= groups.length && printed_card?(groups[i, n]) }
          spans << [start, start + groups[i, count].sum(&:length) + count - 1, CARD] if count
          start += groups[i].length + 1
        end
      end
      spans
    end
    private_class_method :printed_card_spans

    # A name and a domain around every `@`, so `a@b.com@c.com` is two overlapping addresses. Each
    # part is read at most twice, so time stays linear in the text.
    def email_spans(str)
      spans = []
      each_match(str, EMAIL_CHARACTERS) do |match, first, _|
        match[0].split("@", -1).each_cons(2) do |name, rest|
          at = first + name.length
          domain = rest[EMAIL_DOMAIN]
          spans << [first + (name.index(/\w/) || 0), at + 1 + domain.length, EMAIL] if domain && !name.empty?
          first = at + 1
        end
      end
      spans
    end
    private_class_method :email_spans

    # Whether the groups are a card as printed: whole, in fours, or 4-6-4 and 4-6-5.
    def printed_card?(groups)
      sizes = groups.map(&:length)
      return false unless sizes.sum.between?(13, 19)

      fours = sizes[0...-1].all?(4) && (sizes.length == 1 || sizes.last <= 4)
      return false unless fours || [[4, 6, 4], [4, 6, 5]].include?(sizes)

      digits = groups.join
      issued_by_a_network?(digits) && luhn_valid?(digits)
    end
    private_class_method :printed_card?

    # How card networks' numbers start: 3 to 6, or Mastercard's 16-digit 2221 to 2720.
    def issued_by_a_network?(digits)
      digits.match?(/\A[3-6]/) || (digits.length == 16 && digits[0, 4].to_i.between?(2221, 2720))
    end
    private_class_method :issued_by_a_network?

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
