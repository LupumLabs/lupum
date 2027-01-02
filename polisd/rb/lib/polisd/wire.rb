# frozen_string_literal: true

require "json"

module Polisd
  # Canonical `polis.local.v2` wire schema identifier.
  SCHEMA = "polis.local.v2"
  # Maximum request size in bytes (including transport newline and address prefix).
  MAX_REQUEST_BYTES = 1 << 20
  # Maximum answer size in bytes (including trailing newline).
  MAX_ANSWER_BYTES = 4 << 20
  MAX_ANSWER_ITEMS = MAX_ANSWER_BYTES / 8
  MAX_PRINCIPAL_BYTES = 64
  MAX_TOPIC_BYTES = 59
  MAX_KEY_BYTES = 128
  MAX_HANDLE_BYTES = 128
  MAX_PRINCIPALS = 256
  MAX_CAPABILITIES = 64
  MAX_VERB_BYTES = 64
  MAX_MESSAGE_BODY_BYTES = 16 * 1024
  MAX_SELECTIONS = 16
  MAX_THREAD_RECIPIENTS = 8
  MIN_RESUME_BYTES = 256
  MAX_RESUME_BYTES = 65_536
  MAX_FOR_SECONDS = ((1 << 64) - 1) / 1_000_000_000
  MAX_U64 = (1 << 64) - 1
  MAX_BOARD_PAGE = 64
  MAX_TRANSCRIPT_PAGE = 64
  MAX_INBOX_ITEMS = 1024
  MAX_INBOX_NOTICES = 8
  MAX_PAIR_NOTES = 16
  MAX_ALERTS = MAX_PRINCIPALS * MAX_PAIR_NOTES

  # Canonical wire helpers and validators matching `polisd::wire`.
  module Wire
    NAME_RE = /\A[a-z0-9._:-]+\z/n
    HANDLE_RE = /\A[A-Za-z0-9._:-]+\z/n
    CAP_PART_RE = /\A[a-z0-9]+\z/n
    REFUSAL_CODE_RE = /\A[a-z0-9_]+\z/n
    HEX32_RE = /\A[0-9a-f]{32}\z/n
    CORE_VERBS = %w[
      capabilities post ack announce clear resolve_clear
      board inbox read watch resume inspect
    ].freeze
    RESERVED_VERBS = (CORE_VERBS + %w[done clear_target show event]).freeze
    EFFECTS = %w[read write stream].freeze
    SIGNALS = %w[ack fyi ask urgent].freeze

    EARLY_REFUSALS = {
      '{"error":{"code":"busy","text":"the daemon has too much to do; try again"},"schema":"polis.local.v1"}' =>
        "the daemon has too much to do; try again",
      '{"error":{"code":"busy","text":"the daemon is stopping; start it again"},"schema":"polis.local.v1"}' =>
        "the daemon is stopping; start it again",
      '{"error":{"code":"busy","text":"the request did not arrive in time; try again"},"schema":"polis.local.v1"}' =>
        "the request did not arrive in time; try again",
      '{"error":{"code":"busy","text":"this reached the daemon of another state directory, which did nothing; try again"},"schema":"polis.local.v1"}' =>
        "this reached the daemon of another state directory, which did nothing; try again"
    }.freeze

    module_function

    def sort_json(value)
      case value
      when Hash
        sorted = {}
        value.keys.sort_by(&:b).each do |key|
          sorted[key] = sort_json(value[key])
        end
        sorted
      when Array
        value.map { |item| sort_json(item) }
      else
        value
      end
    end

    def canonical_json(value)
      JSON.generate(sort_json(value)).encode(Encoding::UTF_8)
    end

    def check_budget!(bytes, limit, max_items = limit / 32)
      raw = bytes.b
      raise ProtocolError.new("wire budget exceeded", code: :limit) if raw.bytesize >= limit

      depth = 0
      items = 0
      quoted = false
      escaped = false
      raw.each_byte do |byte|
        if quoted
          quoted = false if !escaped && byte == 34 # "
          escaped = !escaped && byte == 92 # \
          next
        end
        case byte
        when 34 # "
          quoted = true
        when 91, 123 # [ {
          depth += 1
          raise ProtocolError.new("wire budget exceeded", code: :limit) if depth > 32

          items += 1
        when 93, 125 # ] }
          raise ProtocolError.new("expected a canonical JSON object", code: :encoding) if depth.zero?

          depth -= 1
        when 44 # ,
          items += 1
        end
        raise ProtocolError.new("wire budget exceeded", code: :limit) if items > max_items
      end
    end

    def parse_canonical_object(bytes, limit: MAX_REQUEST_BYTES, max_items: limit / 32)
      raise ProtocolError.new("expected a canonical JSON object", code: :encoding) unless bytes.is_a?(String)

      raw = bytes.b
      check_budget!(raw, limit, max_items)
      utf8 = bytes.dup.force_encoding(Encoding::UTF_8)
      raise ProtocolError.new("expected a canonical JSON object", code: :encoding) unless utf8.valid_encoding?

      parsed = begin
        JSON.parse(utf8, max_nesting: 34)
      rescue JSON::ParserError, JSON::NestingError
        raise ProtocolError.new("expected a canonical JSON object", code: :encoding)
      end
      raise ProtocolError.new("expected a canonical JSON object", code: :encoding) unless parsed.is_a?(Hash)

      reencoded = canonical_json(parsed).b
      raise ProtocolError.new("expected a canonical JSON object", code: :encoding) unless reencoded == raw

      parsed
    end

    def u64?(value)
      value.is_a?(Integer) && value >= 0 && value <= MAX_U64
    end

    def valid_extension_verb?(text)
      return false unless text.is_a?(String) && text.ascii_only?
      return false if text.empty? || text.bytesize > MAX_VERB_BYTES

      first = text.getbyte(0)
      return false unless first >= 97 && first <= 122 # a..z
      return false if text.end_with?(".")

      prev_dot = false
      text.each_byte do |b|
        ok = (b >= 97 && b <= 122) || (b >= 48 && b <= 57) || b == 46 || b == 95 || b == 45
        return false if !ok || (b == 46 && prev_dot)

        prev_dot = (b == 46)
      end
      true
    end
  end

  # Exact participant name in `[a-z0-9._:-]`, 1 to 64 bytes.
  class Principal
    include Comparable

    attr_reader :value

    def initialize(name)
      unless name.is_a?(String) && name.ascii_only? &&
             name.bytesize.between?(1, MAX_PRINCIPAL_BYTES) &&
             Wire::NAME_RE.match?(name)
        raise ProtocolError.new("invalid principal", code: :principal)
      end

      @value = name.dup.freeze
      freeze
    end

    def self.coerce(input)
      input.is_a?(self) ? input : new(input)
    end

    def to_s
      @value
    end

    def inspect
      "Principal(#{@value.inspect})"
    end

    def <=>(other)
      return nil unless other.is_a?(Principal)

      @value.b <=> other.value.b
    end

    def eql?(other)
      other.is_a?(Principal) && @value == other.value
    end

    def hash
      [self.class, @value].hash
    end
  end

  # Exact topic name in `[a-z0-9._:-]`, 1 to 59 bytes.
  class Topic
    include Comparable

    attr_reader :value

    def initialize(topic)
      unless topic.is_a?(String) && topic.ascii_only? &&
             topic.bytesize.between?(1, MAX_TOPIC_BYTES) &&
             Wire::NAME_RE.match?(topic)
        raise ProtocolError.new("invalid topic", code: :payload)
      end

      @value = topic.dup.freeze
      freeze
    end

    def self.coerce(input)
      input.is_a?(self) ? input : new(input)
    end

    def to_s
      @value
    end

    def inspect
      "Topic(#{@value.bytesize} bytes)"
    end

    def <=>(other)
      return nil unless other.is_a?(Topic)

      @value.b <=> other.value.b
    end

    def eql?(other)
      other.is_a?(Topic) && @value == other.value
    end

    def hash
      [self.class, @value].hash
    end
  end

  # Caller idempotency key in `[a-z0-9._:-]`, 1 to 128 bytes.
  class Idempotency
    include Comparable

    attr_reader :value

    def initialize(key)
      unless key.is_a?(String) && key.ascii_only? &&
             key.bytesize.between?(1, MAX_KEY_BYTES) &&
             Wire::NAME_RE.match?(key)
        raise ProtocolError.new("invalid request identity", code: :identity)
      end

      @value = key.dup.freeze
      freeze
    end

    def self.coerce(input)
      input.is_a?(self) ? input : new(input)
    end

    def to_s
      @value
    end

    def inspect
      "Key(#{@value.bytesize} bytes)"
    end

    def <=>(other)
      return nil unless other.is_a?(Idempotency)

      @value.b <=> other.value.b
    end

    def eql?(other)
      other.is_a?(Idempotency) && @value == other.value
    end

    def hash
      [self.class, @value].hash
    end
  end

  # Opaque thread handle in `[A-Za-z0-9._:-]`, 1 to 128 bytes.
  class ThreadRef
    attr_reader :value

    def initialize(value)
      unless value.is_a?(String) && value.ascii_only? &&
             value.bytesize.between?(1, MAX_HANDLE_BYTES) &&
             Wire::HANDLE_RE.match?(value)
        raise ProtocolError.new("invalid thread handle", code: :payload)
      end

      @value = value.dup.freeze
      freeze
    end

    def self.coerce(input)
      input.is_a?(self) ? input : new(input)
    end

    def to_s
      @value
    end

    def inspect
      "ThreadRef(#{@value.bytesize} bytes)"
    end

    def ==(other)
      other.is_a?(ThreadRef) && @value == other.value
    end
    alias eql? ==

    def hash
      [self.class, @value].hash
    end
  end

  # Opaque continuation cursor in `[A-Za-z0-9._:-]`, 1 to 128 bytes.
  class Cursor
    attr_reader :value

    def initialize(value)
      unless value.is_a?(String) && value.ascii_only? &&
             value.bytesize.between?(1, MAX_HANDLE_BYTES) &&
             Wire::HANDLE_RE.match?(value)
        raise ProtocolError.new("invalid cursor handle", code: :payload)
      end

      @value = value.dup.freeze
      freeze
    end

    def self.coerce(input)
      input.is_a?(self) ? input : new(input)
    end

    def to_s
      @value
    end

    def inspect
      "Cursor(#{@value.bytesize} bytes)"
    end

    def ==(other)
      other.is_a?(Cursor) && @value == other.value
    end
    alias eql? ==

    def hash
      [self.class, @value].hash
    end
  end

  # Signed requested priority in `-20..19`.
  class Nice
    include Comparable

    MIN = -20
    MAX = 19

    attr_reader :value

    def initialize(value)
      unless value.is_a?(Integer) && value >= MIN && value <= MAX
        raise ProtocolError.new("nice is an integer from -20 to 19", code: :payload)
      end

      @value = value
      freeze
    end

    def self.coerce(input)
      return new(0) if input.nil?

      input.is_a?(self) ? input : new(input)
    end

    def self.parse(text)
      unless text.is_a?(String) && /\A[+-]?\d+\z/.match?(text)
        raise ProtocolError.new("nice is an integer from -20 to 19", code: :payload)
      end

      new(text.to_i)
    end

    def to_i
      @value
    end

    def to_s
      @value.to_s
    end

    def inspect
      "Nice(#{@value})"
    end

    def <=>(other)
      return nil unless other.is_a?(Nice)

      @value <=> other.value
    end

    def eql?(other)
      other.is_a?(Nice) && @value == other.value
    end

    def hash
      [self.class, @value].hash
    end
  end

  # Nonempty bounded recipient set in canonical byte order.
  class Recipients
    attr_reader :principals

    def initialize(names)
      raise ProtocolError.new("recipients must be an Array", code: :payload) unless names.is_a?(Array)
      raise ProtocolError.new("at least one principal is required", code: :payload) if names.empty?

      seen = {}
      list = []
      names.each do |entry|
        raise ProtocolError.new("at most #{MAX_PRINCIPALS} principals can be named", code: :limit) if list.length == MAX_PRINCIPALS

        principal = Principal.coerce(entry)
        raise ProtocolError.new("each principal can be named only once", code: :payload) if seen.key?(principal.value)

        seen[principal.value] = true
        list << principal
      end
      @principals = list.sort.freeze
      freeze
    end

    def self.parse(text)
      raise ProtocolError.new("at least one principal is required", code: :payload) unless text.is_a?(String) && !text.empty?

      new(text.split(",", -1))
    end

    def names
      @principals.map(&:value)
    end

    def include?(who)
      target = Principal.coerce(who)
      @principals.any? { |p| p == target }
    end

    def ==(other)
      other.is_a?(Recipients) && @principals == other.principals
    end
    alias eql? ==

    def hash
      [self.class, @principals].hash
    end
  end

  # Announcement audience: all participants or an explicit scoped recipient set.
  class Audience
    attr_reader :recipients

    def initialize(all:, recipients: nil)
      @all = all ? true : false
      @recipients = recipients
      freeze
    end

    def self.all
      new(all: true)
    end

    def self.scoped(names)
      new(all: false, recipients: Recipients.new(names))
    end

    def self.from_csv(text)
      new(all: false, recipients: Recipients.parse(text))
    end

    def all?
      @all
    end

    def includes?(who)
      principal = Principal.coerce(who)
      @all || @recipients.include?(principal)
    end

    def to_wire
      @all ? "all" : @recipients.names
    end

    def ==(other)
      other.is_a?(Audience) && @all == other.all? && @recipients == other.recipients
    end
    alias eql? ==
  end

  # Literal message body with control-character and byte-limit validation.
  class MessageBody
    LIMIT = MAX_MESSAGE_BODY_BYTES

    attr_reader :value

    def initialize(text)
      raise ProtocolError.new("invalid operation payload", code: :payload) unless text.is_a?(String)

      utf8 = text.encode(Encoding::UTF_8)
      raise ProtocolError.new("wire budget exceeded", code: :limit) if utf8.bytesize > LIMIT
      raise ProtocolError.new("invalid operation payload", code: :payload) if utf8.strip.empty?

      utf8.each_char do |ch|
        next if ch == "\n" || ch == "\t"

        if ch.match?(/\p{Cc}/)
          raise ProtocolError.new("invalid operation payload", code: :payload)
        end
      end
      @value = utf8.dup.freeze
      freeze
    rescue Encoding::UndefinedConversionError, Encoding::InvalidByteSequenceError
      raise ProtocolError.new("invalid operation payload", code: :payload)
    end

    def to_s
      @value
    end

    def inspect
      "MessageBody(#{@value.bytesize} bytes)"
    end

    def ==(other)
      other.is_a?(MessageBody) && @value == other.value
    end
    alias eql? ==
  end

  # Dotted capability identifier (`[a-z0-9]` segments separated by `.`, <= 64 bytes).
  class Capability
    include Comparable

    attr_reader :value

    def initialize(name)
      unless name.is_a?(String) && name.ascii_only? && name.bytesize <= 64
        raise ProtocolError.new("invalid capability selection", code: :capabilities)
      end

      parts = name.split(".", -1)
      if parts.empty? || parts.any? { |part| part.empty? || !Wire::CAP_PART_RE.match?(part) }
        raise ProtocolError.new("invalid capability selection", code: :capabilities)
      end

      @value = name.dup.freeze
      freeze
    end

    def self.coerce(input)
      input.is_a?(self) ? input : new(input)
    end

    def to_s
      @value
    end

    def <=>(other)
      return nil unless other.is_a?(Capability)

      @value.b <=> other.value.b
    end

    def eql?(other)
      other.is_a?(Capability) && @value == other.value
    end

    def hash
      [self.class, @value].hash
    end
  end

  # Up to 64 capability identifiers in strictly increasing byte order.
  class Capabilities
    attr_reader :names

    def initialize(names = [])
      raise ProtocolError.new("invalid capability selection", code: :capabilities) unless names.is_a?(Array)

      accepted = []
      names.each do |entry|
        cap = Capability.coerce(entry)
        if accepted.length == MAX_CAPABILITIES || (!accepted.empty? && accepted.last >= cap)
          raise ProtocolError.new("invalid capability selection", code: :capabilities)
        end

        accepted << cap
      end
      @caps = accepted.freeze
      @names = accepted.map(&:value).freeze
      freeze
    end

    def self.discover(answer)
      doc = Wire.parse_canonical_object(answer, limit: MAX_ANSWER_BYTES)
      raise ProtocolError.new("unsupported local protocol version", code: :version) unless doc["schema"] == SCHEMA

      ok = doc["ok"]
      unless doc.length == 2 && ok.is_a?(Hash) && ok.length == 1 && ok.key?("capabilities")
        raise ProtocolError.new("unexpected reply", code: :answer)
      end

      new(ok["capabilities"])
    end

    def length
      @names.length
    end
    alias size length

    def empty?
      @names.empty?
    end

    def include?(name)
      @names.include?(name.to_s)
    end

    def supports?(envelope)
      envelope.requires.all? { |req| @names.include?(req) }
    end

    def supports!(envelope)
      return if supports?(envelope)

      raise ProtocolError.new("required capability unavailable", code: :unsupported)
    end

    def ==(other)
      other.is_a?(Capabilities) && @names == other.names
    end
    alias eql? ==
  end

  # Explicit contract for a registered extension verb.
  class Extension
    attr_reader :verb, :name, :requires, :effect

    def initialize(name, effect, verb: nil, extra_requires: [])
      cap = Capability.coerce(name)
      eff = effect.to_s
      raise ProtocolError.new("unexpected operation effect", code: :effect) unless Wire::EFFECTS.include?(eff)

      if !cap.value.include?(".") || cap.value.start_with?("core.")
        raise ProtocolError.new("unknown or ambiguous operation", code: :operation)
      end

      resolved_verb = verb.nil? ? cap.value : verb.to_s
      if !verb.nil? && (!Wire.valid_extension_verb?(resolved_verb) || Wire::RESERVED_VERBS.include?(resolved_verb))
        raise ProtocolError.new("unknown or ambiguous operation", code: :operation)
      end

      reqs = [cap]
      extra_requires.each do |extra|
        ecap = Capability.coerce(extra)
        raise ProtocolError.new("unknown or ambiguous operation", code: :operation) unless ecap.value.start_with?("core.")

        reqs << ecap unless reqs.include?(ecap)
      end
      reqs.sort!
      @verb = resolved_verb.dup.freeze
      @name = cap.value
      @requires = Capabilities.new(reqs).names
      @effect = eff.freeze
      @extra_requires = extra_requires.map { |e| Capability.coerce(e).value }.freeze
      freeze
    end

    def self.for_verb(verb, name, effect)
      new(name, effect, verb: verb)
    end

    def with_requirement(extra)
      Extension.new(@name, @effect, verb: @verb, extra_requires: @extra_requires + [extra])
    end

    def ==(other)
      other.is_a?(Extension) &&
        @verb == other.verb &&
        @name == other.name &&
        @requires == other.requires &&
        @effect == other.effect
    end
    alias eql? ==
  end

  # Caller-controlled retry identity (`key` or 16-byte `request` token).
  class Retry
    attr_reader :kind, :key_value, :request_hex

    def initialize(kind:, key_value: nil, request_hex: nil)
      @kind = kind
      @key_value = key_value
      @request_hex = request_hex
      freeze
    end

    def self.key(id)
      k = Idempotency.coerce(id)
      new(kind: :key, key_value: k.value)
    end

    def self.request(token)
      hex = if token.is_a?(String) && token.bytesize == 16 && !Wire::HEX32_RE.match?(token)
              token.unpack1("H*")
            elsif token.is_a?(String) && Wire::HEX32_RE.match?(token)
              token.dup
            else
              raise ProtocolError.new("invalid request identity", code: :identity)
            end
      new(kind: :request, request_hex: hex.freeze)
    end

    def key?
      @kind == :key
    end

    def request?
      @kind == :request
    end

    def inspect
      @kind == :key ? "Retry::Key" : "Retry::Request"
    end

    def ==(other)
      other.is_a?(Retry) &&
        @kind == other.kind &&
        @key_value == other.key_value &&
        @request_hex == other.request_hex
    end
    alias eql? ==
  end

  # Checked `polis.local.v2` request envelope.
  class Envelope
    attr_reader :caller, :verb, :effect, :identity, :requires, :payload, :extension

    def initialize(caller:, verb:, payload:, identity: nil, extension: nil)
      @caller = Principal.coerce(caller)
      unless payload.is_a?(Hash)
        raise ProtocolError.new("invalid operation payload", code: :payload)
      end

      canonical_payload = Wire.sort_json(payload)
      if extension
        @extension = extension
        @verb = extension.verb
        @effect = extension.effect
        @requires = extension.requires
      else
        @extension = nil
        @verb = verb.to_s
        @effect = Envelope.core_effect(@verb)
        @requires = Envelope.core_requires(@verb, canonical_payload)
      end

      reuses = (@verb == "post" || @verb == "ack") && canonical_payload["reuse"] == true
      has_id = !identity.nil?
      if (@effect == "write") != has_id ||
         ((@verb == "announce" || @verb == "clear" || reuses) && !identity&.key?) ||
         (@verb == "read" && !identity&.request?)
        raise ProtocolError.new("invalid request identity", code: :identity)
      end

      @identity = identity
      @payload = canonical_payload
      @encoded = encode_internal.freeze
      Wire.check_budget!(@encoded, MAX_REQUEST_BYTES)
      freeze
    end

    def self.core_effect(verb)
      case verb
      when "post", "ack", "announce", "clear", "read"
        "write"
      when "watch"
        "stream"
      when "capabilities", "resolve_clear", "board", "inbox", "resume", "inspect"
        "read"
      else
        raise ProtocolError.new("unknown or ambiguous operation", code: :operation)
      end
    end

    def self.core_requires(verb, payload)
      previews = payload["notices"] == true
      case verb
      when "capabilities"
        raise ProtocolError.new("invalid operation payload", code: :payload) unless payload.empty?

        []
      when "post", "ack"
        ["core.priority"]
      when "announce", "clear", "resolve_clear"
        ["core.announce"]
      when "board"
        ["core.announce.read"]
      when "inbox"
        if payload.key?("delivery")
          raise ProtocolError.new("invalid operation payload", code: :payload) if previews

          ["core.announce.wait", "core.priority.read"]
        elsif previews
          ["core.announce.read", "core.priority.read"]
        else
          ["core.priority.read"]
        end
      when "inspect"
        ["core.priority.read"]
      when "read"
        ["core.inbox.mark"]
      when "watch"
        ["core.watch"]
      when "resume"
        ["core.resume"]
      else
        raise ProtocolError.new("unknown or ambiguous operation", code: :operation)
      end.freeze
    end

    def self.for_extension(caller, extension, payload, identity: nil)
      raise ProtocolError.new("unknown or ambiguous operation", code: :operation) unless extension.is_a?(Extension)

      new(caller: caller, verb: extension.verb, payload: payload, identity: identity, extension: extension)
    end

    def self.decode(bytes, slots: [])
      raise ProtocolError.new("wire budget exceeded", code: :limit) if slots.length > MAX_CAPABILITIES

      doc = Wire.parse_canonical_object(bytes, limit: MAX_REQUEST_BYTES)
      raise ProtocolError.new("unsupported local protocol version", code: :version) unless doc["schema"] == SCHEMA

      caller = Principal.new(doc["as"])
      verb_name = doc["verb"]
      raise ProtocolError.new("unknown or ambiguous operation", code: :operation) unless verb_name.is_a?(String)

      effect_name = doc["effect"]
      raise ProtocolError.new("unexpected operation effect", code: :effect) unless effect_name.is_a?(String)

      advertised = Capabilities.new(doc["requires"])

      extension = nil
      if Wire::CORE_VERBS.include?(verb_name)
        expected_effect = core_effect(verb_name)
        raise ProtocolError.new("unexpected operation effect", code: :effect) unless effect_name == expected_effect
      else
        matching = []
        slots.each do |slot|
          next unless slot.verb == verb_name

          if matching.any? { |s| s.effect != slot.effect || s.requires == slot.requires }
            raise ProtocolError.new("unknown or ambiguous operation", code: :operation)
          end

          matching << slot
        end
        raise ProtocolError.new("unknown or ambiguous operation", code: :operation) if matching.empty?
        raise ProtocolError.new("unexpected operation effect", code: :effect) unless effect_name == matching.first.effect

        extension = matching.find { |s| s.requires == advertised.names }
        raise ProtocolError.new("invalid capability selection", code: :capabilities) unless extension
      end

      has_key = doc.key?("key")
      has_req = doc.key?("request")
      identity = if has_key && !has_req
                   Retry.key(doc["key"])
                 elsif !has_key && has_req
                   Retry.request(doc["request"])
                 elsif !has_key && !has_req
                   nil
                 else
                   raise ProtocolError.new("invalid request identity", code: :identity)
                 end

      expected_fields = 6 + (identity.nil? ? 0 : 1)
      raise ProtocolError.new("invalid envelope fields", code: :envelope) unless doc.length == expected_fields

      payload = doc["payload"]
      raise ProtocolError.new("invalid operation payload", code: :payload) unless payload.is_a?(Hash)

      env = new(caller: caller, verb: verb_name, payload: payload, identity: identity, extension: extension)
      raise ProtocolError.new("invalid capability selection", code: :capabilities) unless env.requires == advertised.names

      env
    end

    def encode
      @encoded.dup
    end

    def to_json(*_args)
      @encoded.dup
    end

    def inspect
      "Envelope(verb=#{@verb.inspect}, identity=#{@identity.inspect})"
    end

    def ==(other)
      other.is_a?(Envelope) && @encoded == other.encode
    end
    alias eql? ==

    private

    def encode_internal
      obj = {
        "as" => @caller.value,
        "effect" => @effect,
        "payload" => @payload,
        "requires" => @requires,
        "schema" => SCHEMA,
        "verb" => @verb
      }
      if @identity&.key?
        obj["key"] = @identity.key_value
      elsif @identity&.request?
        obj["request"] = @identity.request_hex
      end
      Wire.canonical_json(obj)
    end
  end

  # Typed write operation (`post`, `ack`, `heartbeat`, `read`, `announce`, `clear`).
  class Write
    attr_reader :kind, :fields

    def initialize(kind:, verb:, fields:)
      @kind = kind
      @verb = verb
      @fields = fields.freeze
      freeze
    end

    def self.note(to:, topic:, body:, nice: 0, decision: false, reuse: false)
      recipient = Principal.coerce(to)
      subj = Topic.coerce(topic)
      n = Nice.coerce(nice)
      msg_body = MessageBody.new(body)
      raise ProtocolError.new("invalid operation payload", code: :payload) if decision && n.value > 0

      new(
        kind: :post,
        verb: "post",
        fields: {
          destination: :note,
          to: recipient.value,
          topic: subj.value,
          reuse: reuse ? true : false,
          nice: n.value,
          decision: decision ? true : false,
          body: msg_body.value
        }
      )
    end

    def self.post(thread:, body:, nice: 0, decision: false, reply: nil, to: nil)
      t = ThreadRef.coerce(thread)
      n = Nice.coerce(nice)
      msg_body = MessageBody.new(body)
      raise ProtocolError.new("invalid operation payload", code: :payload) if decision && n.value > 0
      raise ProtocolError.new("invalid operation payload", code: :payload) if !reply.nil? && !Wire.u64?(reply)

      recipients = nil
      unless to.nil?
        r = Recipients.new(to)
        raise ProtocolError.new("wire budget exceeded", code: :limit) if r.names.length > MAX_THREAD_RECIPIENTS

        recipients = r.names
      end

      new(
        kind: :post,
        verb: "post",
        fields: {
          destination: :thread,
          thread: t.value,
          reply: reply,
          to: recipients,
          nice: n.value,
          decision: decision ? true : false,
          body: msg_body.value
        }
      )
    end

    def self.ack(thread:, reply:, body:, to: nil)
      t = ThreadRef.coerce(thread)
      raise ProtocolError.new("invalid operation payload", code: :payload) unless Wire.u64?(reply)

      msg_body = MessageBody.new(body)
      recipients = nil
      unless to.nil?
        r = Recipients.new(to)
        raise ProtocolError.new("wire budget exceeded", code: :limit) if r.names.length > MAX_THREAD_RECIPIENTS

        recipients = r.names
      end

      new(
        kind: :ack,
        verb: "ack",
        fields: {
          destination: :thread,
          thread: t.value,
          reply: reply,
          to: recipients,
          body: msg_body.value
        }
      )
    end

    def self.heartbeat(body:, thread: nil, reply: nil, to: nil, note_to: nil, topic: nil, reuse: false)
      msg_body = MessageBody.new(body)
      if !thread.nil? && note_to.nil? && topic.nil?
        raise ProtocolError.new("invalid operation payload", code: :payload) if reuse
        raise ProtocolError.new("invalid operation payload", code: :payload) if !reply.nil? && !Wire.u64?(reply)

        recipients = nil
        unless to.nil?
          r = Recipients.new(to)
          raise ProtocolError.new("wire budget exceeded", code: :limit) if r.names.length > MAX_THREAD_RECIPIENTS

          recipients = r.names
        end
        new(
          kind: :heartbeat,
          verb: "ack",
          fields: {
            destination: :thread,
            thread: ThreadRef.coerce(thread).value,
            reply: reply,
            to: recipients,
            body: msg_body.value
          }
        )
      elsif thread.nil? && !note_to.nil? && !topic.nil? && reply.nil? && to.nil?
        new(
          kind: :heartbeat,
          verb: "ack",
          fields: {
            destination: :note,
            to: Principal.coerce(note_to).value,
            topic: Topic.coerce(topic).value,
            reuse: reuse ? true : false,
            body: msg_body.value
          }
        )
      else
        raise ProtocolError.new("invalid operation payload", code: :payload)
      end
    end

    def self.read(inbox:)
      raise ProtocolError.new("invalid operation payload", code: :payload) unless Wire.u64?(inbox)

      new(kind: :read, verb: "read", fields: { inbox: inbox })
    end

    def self.announce(topic:, audience:, body:, nice: 0, for_seconds: nil)
      subj = Topic.coerce(topic)
      aud = case audience
            when Audience then audience
            when "all", :all then Audience.all
            when Array then Audience.scoped(audience)
            else raise ProtocolError.new("invalid operation payload", code: :payload)
            end
      n = Nice.coerce(nice)
      msg_body = MessageBody.new(body)
      unless for_seconds.nil?
        unless for_seconds.is_a?(Integer) && for_seconds >= 1
          raise ProtocolError.new("invalid operation payload", code: :payload)
        end
        raise ProtocolError.new("wire budget exceeded", code: :limit) if for_seconds > MAX_FOR_SECONDS
      end

      new(
        kind: :announce,
        verb: "announce",
        fields: {
          topic: subj.value,
          audience: aud,
          nice: n.value,
          for_seconds: for_seconds,
          body: msg_body.value
        }
      )
    end

    def self.clear(topic:, thread:, source:)
      subj = Topic.coerce(topic)
      t = ThreadRef.coerce(thread)
      unless source.is_a?(Integer) && source >= 1 && source <= MAX_U64
        raise ProtocolError.new("invalid operation payload", code: :payload)
      end

      new(
        kind: :clear,
        verb: "clear",
        fields: {
          topic: subj.value,
          thread: t.value,
          source: source
        }
      )
    end

    def self.decode(envelope)
      raise ProtocolError.new("invalid request identity", code: :identity) if envelope.identity.nil?

      map = envelope.payload.dup
      write = case envelope.verb
              when "read"
                inbox = map.delete("inbox")
                raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

                read(inbox: inbox)
              when "post", "ack"
                to_raw = map.delete("to")
                to_list = to_raw.nil? ? nil : decode_sorted_recipients(to_raw)
                body = map.delete("body")
                if map.key?("thread")
                  t = map.delete("thread")
                  reply = map.delete("reply")
                  if envelope.verb == "post"
                    nice = map.key?("nice") ? map.delete("nice") : 0
                    decision = take_flag(map, "decision")
                    raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

                    post(thread: t, body: body, nice: nice, decision: decision, reply: reply, to: to_list)
                  elsif take_flag(map, "heartbeat")
                    raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

                    heartbeat(body: body, thread: t, reply: reply, to: to_list)
                  else
                    raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

                    ack(thread: t, reply: reply, body: body, to: to_list)
                  end
                else
                  raise ProtocolError.new("invalid operation payload", code: :payload) unless to_list.is_a?(Array) && to_list.length == 1

                  subj = map.delete("topic")
                  reuse = take_flag(map, "reuse")
                  if envelope.verb == "post"
                    nice = map.key?("nice") ? map.delete("nice") : 0
                    decision = take_flag(map, "decision")
                    raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

                    note(to: to_list.first, topic: subj, body: body, nice: nice, decision: decision, reuse: reuse)
                  elsif take_flag(map, "heartbeat")
                    raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

                    heartbeat(body: body, note_to: to_list.first, topic: subj, reuse: reuse)
                  else
                    raise ProtocolError.new("invalid operation payload", code: :payload)
                  end
                end
              when "announce"
                aud_raw = map.delete("audience")
                aud = aud_raw == "all" ? Audience.all : Audience.scoped(decode_sorted_recipients(aud_raw))
                subj = map.delete("topic")
                raise ProtocolError.new("invalid operation payload", code: :payload) unless map.key?("nice")

                nice = map.delete("nice")
                for_secs = map.delete("for_seconds")
                body = map.delete("body")
                raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

                announce(topic: subj, audience: aud, body: body, nice: nice, for_seconds: for_secs)
              when "clear"
                subj = map.delete("topic")
                t = map.delete("thread")
                src = map.delete("source")
                raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

                clear(topic: subj, thread: t, source: src)
              else
                raise ProtocolError.new("unknown or ambiguous operation", code: :operation)
              end
      write.check_identity!(envelope.identity)
      write
    end

    def self.decode_sorted_recipients(raw)
      raise ProtocolError.new("invalid operation payload", code: :payload) unless raw.is_a?(Array)
      raise ProtocolError.new("wire budget exceeded", code: :limit) if raw.length > MAX_PRINCIPALS

      principals = raw.map do |entry|
        begin
          Principal.new(entry)
        rescue ProtocolError
          raise ProtocolError.new("invalid operation payload", code: :payload)
        end
      end
      principals.each_cons(2) do |a, b|
        raise ProtocolError.new("invalid operation payload", code: :payload) unless a < b
      end
      raise ProtocolError.new("invalid operation payload", code: :payload) if principals.empty?

      principals.map(&:value)
    end
    private_class_method :decode_sorted_recipients

    def self.take_flag(map, key)
      return false unless map.key?(key)

      val = map.delete(key)
      raise ProtocolError.new("invalid operation payload", code: :payload) unless val == true || val == false

      val
    end
    private_class_method :take_flag

    def check_identity!(identity)
      raise ProtocolError.new("invalid request identity", code: :identity) unless identity.is_a?(Retry)

      if @kind == :read
        raise ProtocolError.new("invalid request identity", code: :identity) unless identity.request?

        return
      end
      return unless identity.request?

      allowed = (@kind == :post || @kind == :ack || @kind == :heartbeat) &&
                (@fields[:destination] == :thread || !@fields[:reuse])
      raise ProtocolError.new("invalid request identity", code: :identity) unless allowed
    end

    def prepare(caller, identity)
      check_identity!(identity)
      payload = case @kind
                when :post, :ack, :heartbeat
                  out = { "body" => @fields[:body] }
                  if @fields[:destination] == :note
                    out["to"] = [@fields[:to]]
                    out["topic"] = @fields[:topic]
                    out["reuse"] = true if @fields[:reuse]
                  else
                    out["thread"] = @fields[:thread]
                    out["reply"] = @fields[:reply] unless @fields[:reply].nil?
                    out["to"] = @fields[:to] unless @fields[:to].nil?
                  end
                  if @kind == :post
                    out["nice"] = @fields[:nice]
                    out["decision"] = true if @fields[:decision]
                  elsif @kind == :heartbeat
                    out["heartbeat"] = true
                  end
                  out
                when :read
                  { "inbox" => @fields[:inbox] }
                when :announce
                  out = {
                    "topic" => @fields[:topic],
                    "nice" => @fields[:nice],
                    "audience" => @fields[:audience].to_wire,
                    "body" => @fields[:body]
                  }
                  out["for_seconds"] = @fields[:for_seconds] unless @fields[:for_seconds].nil?
                  out
                when :clear
                  {
                    "topic" => @fields[:topic],
                    "thread" => @fields[:thread],
                    "source" => @fields[:source]
                  }
                end
      Envelope.new(caller: caller, verb: @verb, payload: payload, identity: identity)
    end

    def to_h
      out = { kind: @kind }.merge(@fields)
      out[:audience] = out[:audience].to_wire if out[:audience].is_a?(Audience)
      out
    end

    def ==(other)
      other.is_a?(Write) && @kind == other.kind && @fields == other.fields
    end
    alias eql? ==
  end

  # Typed read or stream query.
  class Query
    UNSET = Object.new.freeze
    private_constant :UNSET

    attr_reader :kind, :payload

    def initialize(kind:, verb:, payload:)
      @kind = kind
      @verb = verb
      @payload = Wire.sort_json(payload).freeze
      freeze
    end

    def self.capabilities
      new(kind: :capabilities, verb: "capabilities", payload: {})
    end

    def self.resolve_clear(key:, topic:)
      new(
        kind: :resolve_clear,
        verb: "resolve_clear",
        payload: {
          "key" => Idempotency.coerce(key).value,
          "topic" => Topic.coerce(topic).value
        }
      )
    end

    def self.board(topic: nil, expired: false, seals: false, before: nil)
      out = {}
      out["expired"] = true if expired
      out["seals"] = true if seals
      out["topic"] = Topic.coerce(topic).value unless topic.nil?
      out["before"] = Cursor.coerce(before).value unless before.nil?
      new(kind: :board, verb: "board", payload: out)
    end

    def self.inspect_thread(thread:, start: nil, from: nil, tail: nil, seals: false)
      raise ProtocolError.new("invalid operation payload", code: :payload) if !start.nil? && !from.nil?
      raise ProtocolError.new("invalid operation payload", code: :payload) if !tail.nil? && !from.nil?
      raise ProtocolError.new("invalid operation payload", code: :payload) if !tail.nil? && !Wire.u64?(tail)

      out = { "thread" => ThreadRef.coerce(thread).value }
      out["start"] = Cursor.coerce(start).value unless start.nil?
      out["from"] = Cursor.coerce(from).value unless from.nil?
      out["seals"] = true if seals
      out["tail"] = tail unless tail.nil?
      new(kind: :inspect, verb: "inspect", payload: out)
    end

    # Preserves `Module#inspect` when called with zero arguments (e.g. Minitest),
    # while supporting `Query.inspect(thread: ...)` ergonomically.
    def self.inspect(thread: UNSET, start: nil, from: nil, tail: nil, seals: false)
      return super() if thread.equal?(UNSET)

      inspect_thread(thread: thread, start: start, from: from, tail: tail, seals: seals)
    end

    def self.inbox(
      start: nil,
      since: nil,
      skip: nil,
      focus: false,
      only: nil,
      mute: nil,
      min: nil,
      urgent: false,
      all: false,
      notices: false,
      seals: false,
      receipt: false,
      delivery: :mail
    )
      raise ProtocolError.new("invalid operation payload", code: :payload) if !start.nil? && !since.nil?
      unless skip.nil?
        unless skip.is_a?(Integer) && skip >= 1 && skip <= MAX_U64
          raise ProtocolError.new("invalid operation payload", code: :payload)
        end
      end

      out = {}
      out["start"] = Cursor.coerce(start).value unless start.nil?
      out["since"] = Cursor.coerce(since).value unless since.nil?
      out["skip"] = skip unless skip.nil?
      view = encode_view(focus: focus, only: only, mute: mute, min: min)
      out["view"] = view unless view.nil?
      out["urgent"] = true if urgent

      case delivery.to_s
      when "mail"
        out["all"] = true if all
        out["notices"] = true if notices
        out["seals"] = true if seals
        out["peek"] = true unless receipt
      when "active"
        raise ProtocolError.new("invalid operation payload", code: :payload) if all || notices || receipt

        out["delivery"] = "active"
        out["seals"] = true
        out["peek"] = true
      when "pending"
        raise ProtocolError.new("invalid operation payload", code: :payload) if all || notices

        out["delivery"] = "pending"
        out["seals"] = true
        out["peek"] = true unless receipt
      else
        raise ProtocolError.new("invalid operation payload", code: :payload)
      end

      new(kind: :inbox, verb: "inbox", payload: out)
    end

    def self.watch(start: nil, since: nil, focus: false, only: nil, mute: nil, min: nil, urgent: false)
      raise ProtocolError.new("invalid operation payload", code: :payload) if !start.nil? && !since.nil?

      out = {}
      out["start"] = Cursor.coerce(start).value unless start.nil?
      out["since"] = Cursor.coerce(since).value unless since.nil?
      view = encode_view(focus: focus, only: only, mute: mute, min: min)
      out["view"] = view unless view.nil?
      out["urgent"] = true if urgent
      new(kind: :watch, verb: "watch", payload: out)
    end

    def self.resume(max_bytes:, thread: nil, since: nil, at: nil)
      unless max_bytes.is_a?(Integer) && max_bytes.between?(MIN_RESUME_BYTES, MAX_RESUME_BYTES)
        raise ProtocolError.new("wire budget exceeded", code: :limit)
      end

      out = { "max_bytes" => max_bytes }
      out["thread"] = ThreadRef.coerce(thread).value unless thread.nil?
      out["since"] = Cursor.coerce(since).value unless since.nil?
      out["at"] = Cursor.coerce(at).value unless at.nil?
      new(kind: :resume, verb: "resume", payload: out)
    end

    def self.decode(envelope)
      map = envelope.payload.dup
      case envelope.verb
      when "capabilities"
        raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

        capabilities
      when "resolve_clear"
        key = map.delete("key")
        topic = map.delete("topic")
        raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

        resolve_clear(key: key, topic: topic)
      when "board"
        before = map.delete("before")
        topic = map.delete("topic")
        expired = take_flag(map, "expired")
        seals = take_flag(map, "seals")
        raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

        board(topic: topic, expired: expired, seals: seals, before: before)
      when "inspect"
        start = map.delete("start")
        from = map.delete("from")
        tail = map.delete("tail")
        thread = map.delete("thread")
        seals = take_flag(map, "seals")
        raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

        inspect_thread(thread: thread, start: start, from: from, tail: tail, seals: seals)
      when "inbox"
        start = map.delete("start")
        since = map.delete("since")
        skip = map.delete("skip")
        view_raw = map.delete("view")
        view_opts = decode_view(view_raw)
        urgent = take_flag(map, "urgent")
        all = take_flag(map, "all")
        notices = take_flag(map, "notices")
        seals = take_flag(map, "seals")
        receipt = !take_flag(map, "peek")
        mode = map.delete("delivery")
        raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

        if mode.nil?
          delivery = :mail
        else
          raise ProtocolError.new("invalid operation payload", code: :payload) if all || notices || !seals

          if mode == "active" && !receipt
            delivery = :active
          elsif mode == "pending"
            delivery = :pending
          else
            raise ProtocolError.new("invalid operation payload", code: :payload)
          end
        end
        inbox(
          start: start,
          since: since,
          skip: skip,
          focus: view_opts[:focus],
          only: view_opts[:only],
          mute: view_opts[:mute],
          min: view_opts[:min],
          urgent: urgent,
          all: all,
          notices: notices,
          seals: seals,
          receipt: receipt,
          delivery: delivery
        )
      when "watch"
        start = map.delete("start")
        since = map.delete("since")
        view_opts = decode_view(map.delete("view"))
        urgent = take_flag(map, "urgent")
        raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

        watch(
          start: start,
          since: since,
          focus: view_opts[:focus],
          only: view_opts[:only],
          mute: view_opts[:mute],
          min: view_opts[:min],
          urgent: urgent
        )
      when "resume"
        thread = map.delete("thread")
        since = map.delete("since")
        at = map.delete("at")
        max_bytes = map.delete("max_bytes")
        raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty? && Wire.u64?(max_bytes)

        resume(max_bytes: max_bytes, thread: thread, since: since, at: at)
      else
        raise ProtocolError.new("unknown or ambiguous operation", code: :operation)
      end
    end

    def self.encode_selectors(items)
      return nil if items.nil?
      raise ProtocolError.new("invalid operation payload", code: :payload) unless items.is_a?(Array)
      raise ProtocolError.new("wire budget exceeded", code: :limit) if items.length > MAX_SELECTIONS

      encoded = items.map do |item|
        case item
        when Principal
          { "agent" => item.value }
        when ThreadRef
          item.value
        when String
          ThreadRef.new(item).value
        when Hash
          raise ProtocolError.new("invalid operation payload", code: :payload) unless item.length == 1

          if item.key?("agent") || item.key?(:agent)
            { "agent" => Principal.coerce(item["agent"] || item[:agent]).value }
          elsif item.key?("thread") || item.key?(:thread)
            ThreadRef.coerce(item["thread"] || item[:thread]).value
          else
            raise ProtocolError.new("invalid operation payload", code: :payload)
          end
        else
          raise ProtocolError.new("invalid operation payload", code: :payload)
        end
      end
      encoded.empty? ? nil : encoded
    end
    private_class_method :encode_selectors

    def self.encode_view(focus:, only:, mute:, min:)
      has_filter = !only.nil? || !mute.nil? || !min.nil?
      raise ProtocolError.new("invalid operation payload", code: :payload) if focus && has_filter
      return "focus" if focus
      return nil unless has_filter

      out = {}
      enc_only = encode_selectors(only)
      enc_mute = encode_selectors(mute)
      out["only"] = enc_only unless enc_only.nil?
      out["mute"] = enc_mute unless enc_mute.nil?
      unless min.nil?
        s = min.to_s
        raise ProtocolError.new("invalid operation payload", code: :payload) unless Wire::SIGNALS.include?(s)

        out["min"] = s
      end
      out
    end
    private_class_method :encode_view

    def self.decode_view(raw)
      return { focus: false, only: nil, mute: nil, min: nil } if raw.nil?
      return { focus: true, only: nil, mute: nil, min: nil } if raw == "focus"
      raise ProtocolError.new("invalid operation payload", code: :payload) unless raw.is_a?(Hash)

      map = raw.dup
      only = map.delete("only")
      mute = map.delete("mute")
      min = map.delete("min")
      raise ProtocolError.new("invalid operation payload", code: :payload) unless map.empty?

      { focus: false, only: only, mute: mute, min: min }
    end
    private_class_method :decode_view

    def self.take_flag(map, key)
      return false unless map.key?(key)

      val = map.delete(key)
      raise ProtocolError.new("invalid operation payload", code: :payload) unless val == true || val == false

      val
    end
    private_class_method :take_flag

    def prepare(caller)
      Envelope.new(caller: caller, verb: @verb, payload: @payload, identity: nil)
    end

    def to_h
      { kind: @kind, payload: @payload }
    end

    def ==(other)
      other.is_a?(Query) && @kind == other.kind && @payload == other.payload
    end
    alias eql? ==
  end

  # Coordinates returned by the host (`thread` and `entry`).
  class Coordinate
    attr_reader :thread, :entry

    def initialize(thread:, entry:)
      @thread = ThreadRef.coerce(thread).value
      raise ProtocolError.new("unexpected reply", code: :answer) unless Wire.u64?(entry)

      @entry = entry
      freeze
    end

    def to_h
      { "thread" => @thread, "entry" => @entry }
    end

    def ==(other)
      other.is_a?(Coordinate) && @thread == other.thread && @entry == other.entry
    end
    alias eql? ==
  end

  # Structured peer refusal diagnostic.
  class Refusal
    attr_reader :code, :text, :first, :state

    def initialize(code, text, first: nil, state: nil)
      unless code.is_a?(String) && code.ascii_only? &&
             code.bytesize.between?(1, 64) && Wire::REFUSAL_CODE_RE.match?(code) &&
             text.is_a?(String) && !text.empty? && text.bytesize <= MAX_MESSAGE_BODY_BYTES
        raise ProtocolError.new("unexpected reply", code: :answer)
      end

      @code = code.dup.freeze
      @text = text.dup.freeze
      @first = first
      @state = state
      freeze
    end

    def self.decode_value(value)
      raise ProtocolError.new("unexpected reply", code: :answer) unless value.is_a?(Hash)

      map = value.dup
      code = map.delete("code")
      text = map.delete("text")
      first = nil
      if map.key?("first")
        f = map.delete("first")
        raise ProtocolError.new("unexpected reply", code: :answer) unless f.is_a?(Hash) && f.length == 2

        first = Coordinate.new(thread: f["thread"], entry: f["entry"])
      end
      state = nil
      if map.key?("state")
        s = map.delete("state")
        raise ProtocolError.new("unexpected reply", code: :answer) unless s.is_a?(String) || s.is_a?(Hash)

        state = Wire.sort_json(s)
      end
      raise ProtocolError.new("unexpected reply", code: :answer) unless map.empty?

      new(code, text, first: first, state: state)
    end

    def encode
      err = { "code" => @code, "text" => @text }
      err["first"] = @first.to_h unless @first.nil?
      err["state"] = @state unless @state.nil?
      Wire.canonical_json({ "schema" => SCHEMA, "error" => err })
    end

    def to_h
      {
        "code" => @code,
        "text" => @text,
        "first" => @first&.to_h,
        "state" => @state
      }
    end

    def inspect
      "Refusal(text_bytes=#{@text.bytesize})"
    end

    def ==(other)
      other.is_a?(Refusal) &&
        @code == other.code &&
        @text == other.text &&
        @first == other.first &&
        @state == other.state
    end
    alias eql? ==
  end

  # Confirmed write receipt correlated against the original write.
  class Receipt
    attr_reader :thread, :entry, :duplicate, :reused, :sealed, :state, :faults

    def initialize(thread:, entry:, duplicate:, reused:, sealed:, state:, faults:)
      @thread = thread
      @entry = entry
      @duplicate = duplicate
      @reused = reused
      @sealed = sealed
      @state = state
      @faults = faults.freeze
      freeze
    end

    def duplicate?
      @duplicate
    end

    def reused?
      @reused
    end

    def sealed?
      @sealed
    end

    def self.decode(request, write, done_hash, answer_hash)
      raise ProtocolError.new("unexpected reply", code: :answer) unless done_hash.is_a?(Hash)

      done = done_hash.dup
      thread_raw = done.delete("thread")
      entry_raw = done.delete("entry")
      begin
        coord = Coordinate.new(thread: thread_raw, entry: entry_raw)
      rescue ProtocolError
        raise ProtocolError.new("unexpected reply", code: :answer)
      end

      raise ProtocolError.new("unexpected reply", code: :answer) unless done.key?("state")

      state = Wire.sort_json(done.delete("state"))
      duplicate = take_bool(done, "duplicate")
      reused = take_bool(done, "reused")
      bits = done.delete("kairos")
      raise ProtocolError.new("unexpected reply", code: :answer) unless Wire.u64?(bits)

      if done.key?("missed")
        missed = done.delete("missed")
        raise ProtocolError.new("unexpected reply", code: :answer) unless missed.is_a?(Array) && missed.empty?
      end

      faults = []
      if done.key?("faults")
        raw_faults = done.delete("faults")
        raise ProtocolError.new("unexpected reply", code: :answer) unless raw_faults.is_a?(Array) && raw_faults.all?(String)

        faults = raw_faults.map(&:dup)
      end
      raise ProtocolError.new("unexpected reply", code: :answer) unless done.empty?

      expected_replayed = if duplicate && request.identity&.request?
                            request.identity.request_hex
                          end
      actual_replayed = answer_hash.delete("replayed")
      raise ProtocolError.new("unexpected reply", code: :answer) unless actual_replayed == expected_replayed

      expected_priority, expected_kairos = projection(write)
      actual_priority = answer_hash.delete("priority")
      if actual_priority != expected_priority || (bits & ~1) != expected_kairos
        raise ProtocolError.new("unexpected reply", code: :answer)
      end

      receipt = new(
        thread: coord.thread,
        entry: coord.entry,
        duplicate: duplicate,
        reused: reused,
        sealed: (bits & 1) == 1,
        state: state,
        faults: faults
      )
      receipt.send(:correlate!, write)
      receipt
    end

    def self.take_bool(map, key)
      return false unless map.key?(key)

      val = map.delete(key)
      raise ProtocolError.new("unexpected reply", code: :answer) unless val == true || val == false

      val
    end
    private_class_method :take_bool

    def self.projection(write)
      plain = lambda do |nice, decision|
        signal = if nice < 0
                   6
                 elsif nice == 0
                   0
                 else
                   4
                 end
        [nice, signal | (decision ? 8 : 0)]
      end
      case write.kind
      when :read
        raise ProtocolError.new("unexpected reply", code: :answer)
      when :announce
        plain.call(write.fields[:nice], false)
      when :clear
        ["ack", 2]
      when :post
        plain.call(write.fields[:nice], write.fields[:decision])
      when :ack
        ["ack", 2]
      when :heartbeat
        ["heartbeat", 18]
      else
        raise ProtocolError.new("unexpected reply", code: :answer)
      end
    end
    private_class_method :projection

    def to_h
      {
        "thread" => @thread,
        "entry" => @entry,
        "duplicate" => @duplicate,
        "reused" => @reused,
        "sealed" => @sealed,
        "state" => @state,
        "faults" => @faults
      }
    end

    def inspect
      "Receipt(duplicate=#{@duplicate}, reused=#{@reused}, faults=#{@faults.length})"
    end

    def ==(other)
      other.is_a?(Receipt) && to_h == other.to_h
    end
    alias eql? ==

    private

    def correlate!(write)
      note = (@state == "note")
      closed = (@state == "closed")
      application = @state.is_a?(Hash) && @state.length == 1 && @state.values.all?(Hash)
      valid = case write.kind
              when :clear
                @thread == write.fields[:thread] && @entry > write.fields[:source] && closed && !@reused
              when :announce
                note || (@duplicate && closed)
              when :post, :ack, :heartbeat
                if write.fields[:destination] == :note
                  (write.fields[:reuse] || !@reused) &&
                    (note || (@duplicate && (closed || application)))
                else
                  reply_entry = write.fields[:reply]
                  !@reused &&
                    @thread == write.fields[:thread] &&
                    (reply_entry.nil? || @entry > reply_entry) &&
                    (note || application || (@duplicate && closed))
                end
              else
                false
              end
      raise ProtocolError.new("unexpected reply", code: :answer) unless valid
    end
  end

  # Single correlated response decoded against its request `Envelope`.
  class Reply
    attr_reader :kind, :capabilities, :receipt, :clear_target, :data, :refusal

    def initialize(kind:, capabilities: nil, receipt: nil, clear_target: nil, data: nil, refusal: nil)
      @kind = kind
      @capabilities = capabilities
      @receipt = receipt
      @clear_target = clear_target
      @data = data
      @refusal = refusal
      freeze
    end

    def self.decode(request, bytes)
      raise ProtocolError.new("expected Envelope", code: :envelope) unless request.is_a?(Envelope)
      raise ProtocolError.new("expected String", code: :encoding) unless bytes.is_a?(String)

      if (early_text = Wire::EARLY_REFUSALS[bytes])
        return new(kind: :refused, refusal: Refusal.new("busy", early_text))
      end

      doc = Wire.parse_canonical_object(bytes, limit: MAX_ANSWER_BYTES, max_items: MAX_ANSWER_ITEMS)
      answer = doc.dup
      raise ProtocolError.new("unsupported local protocol version", code: :version) unless answer.delete("schema") == SCHEMA

      if answer.key?("error")
        err_val = answer.delete("error")
        raise ProtocolError.new("unexpected reply", code: :answer) unless answer.empty?

        return new(kind: :refused, refusal: Refusal.decode_value(err_val))
      end

      ok_raw = answer.delete("ok")
      raise ProtocolError.new("unexpected reply", code: :answer) unless ok_raw.is_a?(Hash)

      ok = ok_raw.dup
      result = case request.verb
               when "capabilities"
                 return new(kind: :capabilities, capabilities: Capabilities.discover(bytes))
               when "post", "announce", "clear", "ack"
                 write = Write.decode(request)
                 done = ok.delete("done")
                 new(kind: :done, receipt: Receipt.decode(request, write, done, answer))
               when "read"
                 Write.decode(request)
                 read_val = ok.delete("read")
                 raise ProtocolError.new("unexpected reply", code: :answer) unless read_val.is_a?(Hash) && read_val.empty?

                 new(kind: :read)
               when "resolve_clear"
                 q = Query.decode(request)
                 target = ok.delete("clear_target")
                 raise ProtocolError.new("unexpected reply", code: :answer) unless target.is_a?(Hash) && target.length == 3

                 coord = Coordinate.new(thread: target["thread"], entry: target["source"])
                 if coord.entry.zero? || target["topic"] != q.payload["topic"]
                   raise ProtocolError.new("unexpected reply", code: :answer)
                 end

                 new(kind: :clear_target, clear_target: coord)
               else
                 query = request.extension ? nil : Query.decode(request)
                 field = case request.verb
                         when "inspect" then "show"
                         when "watch" then "event"
                         else request.verb
                         end
                 val = ok.delete(field)
                 raise ProtocolError.new("unexpected reply", code: :answer) unless val.is_a?(Hash)

                 validate_query_reply!(query, bytes, val) if query
                 new(kind: :data, data: Wire.sort_json(val))
               end

      raise ProtocolError.new("unexpected reply", code: :answer) unless ok.empty? && answer.empty?

      result
    end

    def self.optional_nonzero_u64(hash, key)
      return nil unless hash.key?(key)

      v = hash[key]
      raise ProtocolError.new("unexpected reply", code: :answer) unless Wire.u64?(v) && v > 0

      v
    end
    private_class_method :optional_nonzero_u64

    def self.optional_cursor(hash, key)
      return nil unless hash.key?(key)

      v = hash[key]
      begin
        Cursor.new(v).value
      rescue ProtocolError
        raise ProtocolError.new("unexpected reply", code: :answer)
      end
    end
    private_class_method :optional_cursor

    def self.validate_query_reply!(query, bytes, fields)
      p = query.payload
      case query.kind
      when :inbox
        wake = fields["wake"]
        raise ProtocolError.new("unexpected reply", code: :answer) unless wake == true || wake == false
        raise ProtocolError.new("unexpected reply", code: :answer) unless Wire.u64?(fields["list"])

        delivery = p["delivery"]
        receipt_allowed = (p["peek"] != true) && (delivery.nil? || delivery == "pending")
        if fields.key?("inbox")
          raise ProtocolError.new("unexpected reply", code: :answer) unless receipt_allowed && Wire.u64?(fields["inbox"])
        end

        more_notices = optional_nonzero_u64(fields, "more_notices")
        has_alerts = false
        if delivery.nil?
          if p["notices"] == true
            rows = fields["notices"]
            raise ProtocolError.new("unexpected reply", code: :answer) unless rows.is_a?(Array)
            if rows.length > MAX_INBOX_NOTICES || (!more_notices.nil? && rows.length != MAX_INBOX_NOTICES)
              raise ProtocolError.new("unexpected reply", code: :answer)
            end
          elsif fields.key?("notices") || !more_notices.nil?
            raise ProtocolError.new("unexpected reply", code: :answer)
          end
        else
          raise ProtocolError.new("unexpected reply", code: :answer) unless more_notices.nil?

          if fields.key?("notices")
            rows = fields["notices"]
            raise ProtocolError.new("unexpected reply", code: :answer) unless rows.is_a?(Array)
            if rows.empty? || rows.length > MAX_ALERTS || !wake
              raise ProtocolError.new("unexpected reply", code: :answer)
            end

            has_alerts = true
          end
        end

        items_len = if !fields.key?("items")
                      0
                    elsif fields["items"].is_a?(Array)
                      fields["items"].length
                    else
                      raise ProtocolError.new("unexpected reply", code: :answer)
                    end
        raise ProtocolError.new("unexpected reply", code: :answer) if items_len > MAX_INBOX_ITEMS

        has_hidden = if !fields.key?("background")
                       false
                     elsif fields["background"].is_a?(Hash)
                       true
                     else
                       raise ProtocolError.new("unexpected reply", code: :answer)
                     end

        more = optional_nonzero_u64(fields, "more")
        through = optional_cursor(fields, "through")
        cursor = optional_cursor(fields, "cursor")
        if !more.nil?
          if through.nil? || !cursor.nil? || items_len.zero?
            raise ProtocolError.new("unexpected reply", code: :answer)
          end
        else
          raise ProtocolError.new("unexpected reply", code: :answer) if cursor.nil? || !through.nil?

          if p["since"] == cursor && (items_len > 0 || has_hidden || has_alerts)
            raise ProtocolError.new("unexpected reply", code: :answer)
          end
        end
      when :inspect
        head = fields["head"]
        unless head.is_a?(Hash) && head["thread"] == p["thread"]
          raise ProtocolError.new("unexpected reply", code: :answer)
        end

        posts_len = if !fields.key?("posts")
                      0
                    elsif fields["posts"].is_a?(Array)
                      fields["posts"].length
                    else
                      raise ProtocolError.new("unexpected reply", code: :answer)
                    end
        raise ProtocolError.new("unexpected reply", code: :answer) if posts_len > MAX_TRANSCRIPT_PAGE

        more = optional_nonzero_u64(fields, "more")
        nxt = optional_cursor(fields, "next")
        raise ProtocolError.new("unexpected reply", code: :answer) unless more.nil? == nxt.nil?
        raise ProtocolError.new("unexpected reply", code: :answer) if !more.nil? && posts_len.zero?
        raise ProtocolError.new("unexpected reply", code: :answer) if !p["from"].nil? && nxt == p["from"]

        unless p["tail"].nil?
          limit = p["tail"]
          left = more || 0
          raise ProtocolError.new("unexpected reply", code: :answer) if posts_len > limit || left > (limit - posts_len)
        end
      when :board
        raise ProtocolError.new("unexpected reply", code: :answer) unless Wire.u64?(fields["time"])

        rows_len = if !fields.key?("notices")
                     0
                   elsif fields["notices"].is_a?(Array)
                     fields["notices"].length
                   else
                     raise ProtocolError.new("unexpected reply", code: :answer)
                   end
        more = optional_nonzero_u64(fields, "more")
        nxt = optional_cursor(fields, "next")
        if rows_len > MAX_BOARD_PAGE || (more.nil? != nxt.nil?) || (!more.nil? && rows_len != MAX_BOARD_PAGE)
          raise ProtocolError.new("unexpected reply", code: :answer)
        end
        raise ProtocolError.new("unexpected reply", code: :answer) if !p["before"].nil? && nxt == p["before"]
      when :resume
        raise ProtocolError.new("wire budget exceeded", code: :limit) if bytes.bytesize > p["max_bytes"]
      when :watch
        nil
      else
        raise ProtocolError.new("unexpected reply", code: :answer)
      end
    end
    private_class_method :validate_query_reply!

    def to_h
      out = { kind: @kind }
      out[:capabilities] = @capabilities.names if @capabilities
      out[:receipt] = @receipt.to_h if @receipt
      out[:clear_target] = @clear_target.to_h if @clear_target
      out[:data] = @data if @kind == :data
      out[:refusal] = @refusal.to_h if @refusal
      out
    end

    def ==(other)
      other.is_a?(Reply) && to_h == other.to_h
    end
    alias eql? ==
  end
end
