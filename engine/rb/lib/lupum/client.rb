# frozen_string_literal: true

require "json"
require "net/http"
require "uri"

module Lupum
  # Zero-dependency stdlib Net::HTTP client for hosted (https://lupum.io/api)
  # or local (http://127.0.0.1:8080) Lupum gateways.
  class Client
    DEFAULT_BASE_URL = "https://lupum.io/api"
    OMITTED_PAYLOAD = Object.new.freeze
    PLUGIN_ID_RE = /\A[a-z0-9][a-z0-9._:-]{0,119}\z/
    UNSIGNED_INT_RE = /\A[0-9]+\z/
    STREAM_KIND_RE = /\A[a-z][a-z0-9_]{0,63}\z/
    SPOOR_CONFIDENTIALITIES = %w[public internal confidential restricted].freeze
    SPOOR_INTEGRITIES = %w[trusted untrusted].freeze
    SPOOR_FLOOR_KEYS = %w[confidentiality integrity sources].freeze
    MAX_SPOOR_SOURCES = 128
    DEFAULT_MAX_SSE_LINE_BYTES = 65_536
    DEFAULT_MAX_SSE_EVENT_BYTES = 262_144
    MAX_ERROR_BODY_BYTES = 65_536
    private_constant :OMITTED_PAYLOAD, :PLUGIN_ID_RE, :UNSIGNED_INT_RE, :STREAM_KIND_RE,
                     :SPOOR_CONFIDENTIALITIES, :SPOOR_INTEGRITIES, :SPOOR_FLOOR_KEYS,
                     :MAX_SPOOR_SOURCES, :DEFAULT_MAX_SSE_LINE_BYTES,
                     :DEFAULT_MAX_SSE_EVENT_BYTES, :MAX_ERROR_BODY_BYTES

    attr_reader :base_url, :open_timeout, :read_timeout

    def initialize(
      base_url: ENV.fetch("LUPUM_URL", DEFAULT_BASE_URL),
      bearer_token: ENV["LUPUM_API_TOKEN"],
      open_timeout: 5,
      read_timeout: 30,
      user_agent: "lupum-ruby/#{Lupum::VERSION}"
    )
      @base_url = base_url.to_s.sub(%r{/+\z}, "")
      @bearer_token = bearer_token.to_s.strip.empty? ? nil : bearer_token.to_s
      @open_timeout = open_timeout
      @read_timeout = read_timeout
      @user_agent = user_agent
    end

    # Shows the gateway's host alone: the token is secret, and the rest of a URL can be.
    def inspect
      "#<#{self.class.name} host=#{gateway_host.inspect}>"
    end

    def healthz
      get_json("/healthz")
    end

    def openapi
      get_json("/v1/openapi.json")
    end

    def diagnostics_network
      get_json("/v1/diagnostics/network")
    end

    def metrics
      get_json("/v1/metrics")
    end

    def log(from: nil, limit: nil)
      params = {}
      params[:from] = validate_unsigned_segment(from, "from") unless from.nil?
      params[:limit] = validate_unsigned_segment(limit, "limit") unless limit.nil?
      qs = params.empty? ? "" : "?#{URI.encode_www_form(params)}"
      get_json("/v1/log#{qs}")
    end

    # Streams live Server-Sent Events from GET /v1/stream with strict byte bounds.
    #
    # Yields structured event hashes `{ event:, id:, data:, payload: }` when given a block,
    # or collects up to `max_events` events into an Array when called without a block.
    def stream_events(
      kinds: nil,
      session_id: nil,
      typed_events: false,
      max_events: nil,
      max_line_bytes: DEFAULT_MAX_SSE_LINE_BYTES,
      max_event_bytes: DEFAULT_MAX_SSE_EVENT_BYTES,
      &block
    )
      if max_events.nil? && !block_given?
        raise ArgumentError, "stream_events requires a block or positive max_events"
      end
      unless max_events.nil? || (max_events.is_a?(Integer) && max_events >= 1)
        raise ArgumentError, "max_events must be a positive integer"
      end
      unless max_line_bytes.is_a?(Integer) && max_line_bytes >= 1
        raise ArgumentError, "max_line_bytes must be a positive integer"
      end
      unless max_event_bytes.is_a?(Integer) && max_event_bytes >= 1
        raise ArgumentError, "max_event_bytes must be a positive integer"
      end
      unless typed_events == true || typed_events == false
        raise ArgumentError, "typed_events must be a boolean"
      end

      params = {}
      normalized_kinds = normalize_stream_kinds(kinds)
      params[:kinds] = normalized_kinds unless normalized_kinds.nil?
      params[:session_id] = validate_unsigned_segment(session_id, "session_id") unless session_id.nil?
      params[:typed_events] = "true" if typed_events
      qs = params.empty? ? "" : "?#{URI.encode_www_form(params)}"

      uri = URI.parse("#{@base_url}/v1/stream#{qs}")
      req = Net::HTTP::Get.new(uri)
      apply_headers(req)
      req["Accept"] = "text/event-stream"
      req["Cache-Control"] = "no-cache"

      collected = block_given? ? nil : []
      emitted = 0

      http = Net::HTTP.new(uri.host, uri.port)
      http.use_ssl = uri.scheme == "https"
      http.open_timeout = @open_timeout
      http.read_timeout = @read_timeout
      http.max_retries = 0

      http.start do |conn|
        catch(:lupum_stream_stop) do
          conn.request(req) do |resp|
            code = resp.code.to_i
            unless code.between?(200, 299)
              err_body = read_bounded_body(resp, MAX_ERROR_BODY_BYTES)
              raise Lupum::ApiError.new(
                code,
                resp.message,
                err_body,
                request_id: resp["x-lupum-request-id"],
                redact_secret: @bearer_token
              )
            end

            content_type = resp["content-type"].to_s.split(";", 2).first.to_s.strip.downcase
            unless content_type == "text/event-stream"
              raise Lupum::StreamError, "expected text/event-stream response content-type"
            end

            parser = SseParser.new(max_line_bytes: max_line_bytes, max_event_bytes: max_event_bytes)
            resp.read_body do |chunk|
              parser.feed(chunk) do |ev|
                emitted += 1
                if block_given?
                  yield ev
                else
                  collected << ev
                end
                throw(:lupum_stream_stop) if max_events && emitted >= max_events
              end
            end
          end
        end
      end

      block_given? ? emitted : collected
    end

    def chat(
      prompt: nil,
      messages: nil,
      system: nil,
      model: nil,
      session_id: nil,
      session: nil,
      request_id: nil,
      idempotency_key: nil,
      task_group: nil,
      verify: nil,
      max_output_tokens: nil,
      max_cost_usd: nil,
      max_cost_micro_usd: nil,
      temperature: nil,
      top_p: nil,
      spoor_floor: nil
    )
      payload = {}
      payload[:prompt] = prompt unless prompt.nil?
      payload[:messages] = messages unless messages.nil?
      payload[:system] = system unless system.nil?
      payload[:model] = model unless model.nil?
      payload[:session_id] = session_id unless session_id.nil?
      payload[:session] = session unless session.nil?
      payload[:request_id] = request_id unless request_id.nil?
      payload[:idempotency_key] = idempotency_key unless idempotency_key.nil?
      payload[:task_group] = task_group unless task_group.nil?
      payload[:verify] = verify unless verify.nil?
      payload[:max_output_tokens] = max_output_tokens unless max_output_tokens.nil?
      payload[:max_cost_usd] = max_cost_usd unless max_cost_usd.nil?
      payload[:max_cost_micro_usd] = max_cost_micro_usd unless max_cost_micro_usd.nil?
      payload[:temperature] = temperature unless temperature.nil?
      payload[:top_p] = top_p unless top_p.nil?
      floor = normalize_spoor_floor(spoor_floor)
      payload[:spoor_floor] = floor unless floor.nil?
      post_json("/v1/messages", payload)
    end

    def send_message(
      session_id: nil,
      session: nil,
      request_id: nil,
      idempotency_key: nil,
      prompt: nil,
      system: nil,
      messages: nil,
      task_group: nil,
      verify: nil,
      verifiers: nil,
      inline_verifiers: nil,
      route_hint: nil,
      model: nil,
      max_output_tokens: nil,
      max_cost_usd: nil,
      max_cost_micro_usd: nil,
      spoor_floor: nil
    )
      payload = {}
      payload[:session_id] = session_id unless session_id.nil?
      payload[:session] = session unless session.nil?
      payload[:request_id] = request_id unless request_id.nil?
      payload[:idempotency_key] = idempotency_key unless idempotency_key.nil?
      payload[:prompt] = prompt unless prompt.nil?
      payload[:system] = system unless system.nil?
      payload[:messages] = messages unless messages.nil?
      payload[:task_group] = task_group unless task_group.nil?
      payload[:verify] = verify unless verify.nil?
      payload[:verifiers] = verifiers unless verifiers.nil?
      payload[:inline_verifiers] = inline_verifiers unless inline_verifiers.nil?
      payload[:route_hint] = route_hint unless route_hint.nil?
      payload[:model] = model unless model.nil?
      payload[:max_output_tokens] = max_output_tokens unless max_output_tokens.nil?
      payload[:max_cost_usd] = max_cost_usd unless max_cost_usd.nil?
      payload[:max_cost_micro_usd] = max_cost_micro_usd unless max_cost_micro_usd.nil?
      floor = normalize_spoor_floor(spoor_floor)
      payload[:spoor_floor] = floor unless floor.nil?
      post_json("/v1/messages", payload)
    end

    def rollouts(
      prompt: nil,
      system: nil,
      messages: nil,
      samples: 4,
      routes: nil,
      task_group: nil,
      verifiers: nil,
      inline_verifiers: nil,
      concurrency: 4,
      auto_promote: false,
      expected_policy_version: nil,
      spoor_floor: nil
    )
      payload = { samples: samples, concurrency: concurrency, auto_promote: auto_promote }
      payload[:prompt] = prompt unless prompt.nil?
      payload[:system] = system unless system.nil?
      payload[:messages] = messages unless messages.nil?
      payload[:routes] = routes unless routes.nil?
      payload[:task_group] = task_group unless task_group.nil?
      payload[:verifiers] = verifiers unless verifiers.nil?
      payload[:inline_verifiers] = inline_verifiers unless inline_verifiers.nil?
      payload[:expected_policy_version] = expected_policy_version unless expected_policy_version.nil?
      floor = normalize_spoor_floor(spoor_floor)
      payload[:spoor_floor] = floor unless floor.nil?
      post_json("/v1/rollouts", payload)
    end

    def chat_completions(model: "auto", messages:, max_tokens: nil, seed: nil, stream: false, lupum: nil, spoor_floor: nil)
      if stream
        raise ArgumentError, "chat_completions does not support stream: true; use non-streaming requests"
      end

      payload = { model: model, messages: messages, stream: false }
      payload[:max_tokens] = max_tokens unless max_tokens.nil?
      payload[:seed] = seed unless seed.nil?
      payload[:lupum] = lupum unless lupum.nil?
      floor = normalize_spoor_floor(spoor_floor)
      post_json("/v1/chat/completions", payload, extra_headers: spoor_floor_headers(floor))
    end

    def autopilot_run(goal:, session_id: nil, first_request_id: nil, max_turns: nil, max_total_tokens: nil, max_total_cost_micro_usd: nil, route_hint: nil, task_group: nil, verifiers: nil, spoor_floor: nil)
      payload = { goal: goal }
      payload[:session_id] = session_id unless session_id.nil?
      payload[:first_request_id] = first_request_id unless first_request_id.nil?
      payload[:max_turns] = max_turns unless max_turns.nil?
      payload[:max_total_tokens] = max_total_tokens unless max_total_tokens.nil?
      payload[:max_total_cost_micro_usd] = max_total_cost_micro_usd unless max_total_cost_micro_usd.nil?
      payload[:route_hint] = route_hint unless route_hint.nil?
      payload[:task_group] = task_group unless task_group.nil?
      payload[:verifiers] = verifiers unless verifiers.nil?
      floor = normalize_spoor_floor(spoor_floor)
      payload[:spoor_floor] = floor unless floor.nil?
      post_json("/v1/autopilot/runs", payload)
    end

    def autopilot_cancel(session_id:)
      sid = validate_unsigned_segment(session_id, "session_id")
      post_json("/v1/autopilot/runs/#{sid}/cancel", {})
    end

    def autopilot_pending
      get_json("/v1/autopilot/runs/pending")
    end

    def autopilot_reconcile(
      session_id:,
      request_id:,
      attempt_id:,
      measured_tokens:,
      measured_cost_micro_usd:,
      resume: false
    )
      sid = validate_unsigned_segment(session_id, "session_id")
      post_json("/v1/autopilot/runs/#{sid}/reconcile", {
        request_id: request_id,
        attempt_id: attempt_id,
        measured_tokens: measured_tokens,
        measured_cost_micro_usd: measured_cost_micro_usd,
        resume: resume
      })
    end

    def autopilot_resume(session_id:)
      sid = validate_unsigned_segment(session_id, "session_id")
      post_json("/v1/autopilot/runs/#{sid}/resume", {})
    end

    def policy
      get_json("/v1/policy")
    end

    def policy_history
      get_json("/v1/policy/history")
    end

    def evaluate_optimizer(apply: false, expected_policy_version: nil)
      payload = { apply: apply }
      payload[:expected_policy_version] = expected_policy_version unless expected_policy_version.nil?
      post_json("/v1/optimizer/evaluate", payload)
    end

    def rollback_policy(target_version:, expected_policy_version: nil)
      payload = { target_version: target_version }
      payload[:expected_policy_version] = expected_policy_version unless expected_policy_version.nil?
      post_json("/v1/optimizer/rollback", payload)
    end

    def routes
      get_json("/v1/routes")
    end

    def add_route(route_id:, provider:, model:, weight: 10, max_context_tokens: 32_768, cost_in_micro_usd_per_1k: 0, cost_out_micro_usd_per_1k: 0, enabled: true, reason: nil, expected_policy_version: nil)
      payload = {
        route_id: route_id,
        provider: provider,
        model: model,
        weight: weight,
        max_context_tokens: max_context_tokens,
        cost_in_micro_usd_per_1k: cost_in_micro_usd_per_1k,
        cost_out_micro_usd_per_1k: cost_out_micro_usd_per_1k,
        enabled: enabled
      }
      payload[:reason] = reason unless reason.nil?
      payload[:expected_policy_version] = expected_policy_version unless expected_policy_version.nil?
      post_json("/v1/routes", payload)
    end

    def update_route(route_id:, weight: nil, enabled: nil, max_context_tokens: nil, cost_in_micro_usd_per_1k: nil, cost_out_micro_usd_per_1k: nil, reason: nil, expected_policy_version: nil)
      payload = {}
      payload[:weight] = weight unless weight.nil?
      payload[:enabled] = enabled unless enabled.nil?
      payload[:max_context_tokens] = max_context_tokens unless max_context_tokens.nil?
      payload[:cost_in_micro_usd_per_1k] = cost_in_micro_usd_per_1k unless cost_in_micro_usd_per_1k.nil?
      payload[:cost_out_micro_usd_per_1k] = cost_out_micro_usd_per_1k unless cost_out_micro_usd_per_1k.nil?
      payload[:reason] = reason unless reason.nil?
      payload[:expected_policy_version] = expected_policy_version unless expected_policy_version.nil?
      patch_json("/v1/routes/#{URI.encode_www_form_component(route_id.to_s)}", payload)
    end

    def verifiers
      get_json("/v1/verifiers")
    end

    def tools
      get_json("/v1/tools")
    end

    def plugins
      get_json("/v1/plugins")
    end

    def invoke_plugin(
      plugin_id:,
      operation:,
      payload: OMITTED_PAYLOAD,
      classification: "internal",
      is_external_egress: false
    )
      pid = validate_plugin_id(plugin_id)
      body = {
        operation: operation,
        classification: classification,
        is_external_egress: is_external_egress
      }
      body[:payload] = payload unless payload.equal?(OMITTED_PAYLOAD)
      post_json("/v1/plugins/#{pid}/invoke", body)
    end

    # Sends a verbatim UTF-8 JSON request body to POST /v1/plugins/{plugin_id}/invoke and
    # returns the raw UTF-8 JSON response body without Ruby Float parsing or key collapsing.
    def invoke_plugin_raw(plugin_id:, raw_body_json:)
      pid = validate_plugin_id(plugin_id)
      post_raw_json("/v1/plugins/#{pid}/invoke", raw_body_json.to_s)
    end

    def analytics(**filters)
      params = filters.compact
      qs = params.empty? ? "" : "?#{URI.encode_www_form(params)}"
      get_json("/v1/analytics#{qs}")
    end

    def reset_route_circuit(route_id:)
      post_json("/v1/routes/#{URI.encode_www_form_component(route_id.to_s)}/circuit/reset", {})
    end

    def agent_run(
      goal:,
      system: nil,
      messages: nil,
      route_hint: nil,
      model: nil,
      task_group: nil,
      allowed_tools: nil,
      max_steps: nil,
      max_tool_calls: nil,
      max_output_tokens: nil,
      max_cost_usd: nil,
      max_cost_micro_usd: nil,
      verify: nil,
      verifiers: nil,
      inline_verifiers: nil,
      spoor_floor: nil
    )
      payload = { goal: goal }
      payload[:system] = system unless system.nil?
      payload[:messages] = messages unless messages.nil?
      payload[:route_hint] = route_hint unless route_hint.nil?
      payload[:model] = model unless model.nil?
      payload[:task_group] = task_group unless task_group.nil?
      payload[:allowed_tools] = allowed_tools unless allowed_tools.nil?
      payload[:max_steps] = max_steps unless max_steps.nil?
      payload[:max_tool_calls] = max_tool_calls unless max_tool_calls.nil?
      payload[:max_output_tokens] = max_output_tokens unless max_output_tokens.nil?
      payload[:max_cost_usd] = max_cost_usd unless max_cost_usd.nil?
      payload[:max_cost_micro_usd] = max_cost_micro_usd unless max_cost_micro_usd.nil?
      payload[:verify] = verify unless verify.nil?
      payload[:verifiers] = verifiers unless verifiers.nil?
      payload[:inline_verifiers] = inline_verifiers unless inline_verifiers.nil?
      floor = normalize_spoor_floor(spoor_floor)
      payload[:spoor_floor] = floor unless floor.nil?
      post_json("/v1/agents/run", payload)
    end

    def eval_run(
      cases:,
      suite_name: "eval-suite",
      routes: nil,
      verify: nil,
      max_output_tokens: nil,
      max_cost_usd: nil,
      concurrency: 4,
      auto_promote: false,
      expected_policy_version: nil,
      spoor_floor: nil
    )
      normalized_cases = if cases.is_a?(Array)
                           cases.map { |entry| normalize_eval_case_spoor(entry) }
                         else
                           cases
                         end
      payload = { suite_name: suite_name, cases: normalized_cases, concurrency: concurrency, auto_promote: auto_promote }
      payload[:routes] = routes unless routes.nil?
      payload[:verify] = verify unless verify.nil?
      payload[:max_output_tokens] = max_output_tokens unless max_output_tokens.nil?
      payload[:max_cost_usd] = max_cost_usd unless max_cost_usd.nil?
      payload[:expected_policy_version] = expected_policy_version unless expected_policy_version.nil?
      floor = normalize_spoor_floor(spoor_floor)
      payload[:spoor_floor] = floor unless floor.nil?
      post_json("/v1/evals/run", payload)
    end

    def mcp(method:, params: nil, id: 1)
      payload = { jsonrpc: "2.0", id: id, method: method }
      payload[:params] = params unless params.nil?
      post_json("/v1/mcp", payload)
    end

    def episodes(**filters)
      params = filters.compact
      qs = params.empty? ? "" : "?#{URI.encode_www_form(params)}"
      get_json("/v1/episodes#{qs}")
    end

    def episode(episode_id)
      eid = validate_unsigned_segment(episode_id, "episode_id")
      get_json("/v1/episodes/#{eid}")
    end

    def wolfgang_inspect(text:, mask_sensitive: true, mask_emails: false, prompt_injection: "block", exploit_scan: "block")
      post_json("/v1/wolfgang/inspect", {
        text: text,
        mask_sensitive: mask_sensitive,
        mask_emails: mask_emails,
        prompt_injection: prompt_injection,
        exploit_scan: exploit_scan
      })
    end

    def attest_sign(subject_name:, subject_payload:, materials: [], archive_to_plethos: false)
      post_json("/v1/attest/sign", {
        subject_name: subject_name,
        subject_payload: subject_payload,
        materials: materials,
        archive_to_plethos: archive_to_plethos
      })
    end

    def attest_verify(subject_payload:, envelope:)
      post_json("/v1/attest/verify", { subject_payload: subject_payload, envelope: envelope })
    end

    def attest_sbom(filename:, content:)
      post_json("/v1/attest/sbom", { filename: filename, content: content })
    end

    def data_analyze(csv:, group_by: nil, metric_column: nil, filter_equals: nil, anonymize_columns: [])
      post_json("/v1/data/analyze", {
        csv: csv,
        group_by: group_by,
        metric_column: metric_column,
        filter_equals: filter_equals,
        anonymize_columns: anonymize_columns
      })
    end

    def search_stats
      get_json("/v1/search/stats")
    end

    def search_index(id:, title:, body:, tags: [])
      post_json("/v1/search/index", { id: id, title: title, body: body, tags: tags })
    end

    def search_query(query:, tag: nil, top_k: 5)
      post_json("/v1/search/query", { query: query, tag: tag, top_k: top_k })
    end

    def ops_evaluate_slo(payload)
      post_json("/v1/ops/slo/evaluate", payload)
    end

    def ops_run_chaos_drill(seed: 42, inject_unrecovered_fault: false)
      post_json("/v1/ops/chaos/drill", { seed: seed, inject_unrecovered_fault: inject_unrecovered_fault })
    end

    def ci_audit(filename:, content:)
      post_json("/v1/ci/audit", { filename: filename, content: content })
    end

    def kalos_analyze_document(filename:, content:, format: nil)
      payload = { filename: filename, content: content }
      payload[:format] = format if format
      post_json("/v1/kalos/analyze/document", payload)
    end

    def review_patch(diff:, author: "ruby-sdk")
      post_json("/v1/review/patch", { diff: diff, author: author })
    end

    def get_json(path)
      uri = URI.parse("#{@base_url}#{path}")
      req = Net::HTTP::Get.new(uri)
      apply_headers(req)
      perform_json(uri, req)
    end

    def post_json(path, body, extra_headers: nil)
      JSON.parse(post_raw_json(path, JSON.generate(body), extra_headers: extra_headers))
    end

    def post_raw_json(path, raw_json, extra_headers: nil)
      uri = URI.parse("#{@base_url}#{path}")
      req = Net::HTTP::Post.new(uri)
      req["Content-Type"] = "application/json"
      apply_headers(req)
      extra_headers&.each { |k, v| req[k] = v }
      req.body = raw_json
      perform_raw(uri, req)
    end

    def patch_json(path, body)
      uri = URI.parse("#{@base_url}#{path}")
      req = Net::HTTP::Patch.new(uri)
      req["Content-Type"] = "application/json"
      apply_headers(req)
      req.body = JSON.generate(body)
      perform_json(uri, req)
    end

    private

    # nil for a URL that does not parse: the error would quote it.
    def gateway_host
      URI.parse(@base_url).host
    rescue URI::Error
      nil
    end

    def validate_plugin_id(plugin_id)
      pid = plugin_id.to_s
      if pid.include?("..") || !PLUGIN_ID_RE.match?(pid)
        raise ArgumentError, "invalid plugin_id (must match [a-z0-9][a-z0-9._:-]{0,119} without '..')"
      end

      pid
    end

    def validate_unsigned_segment(value, name)
      s = value.to_s
      raise ArgumentError, "invalid #{name} (expected non-negative integer)" unless UNSIGNED_INT_RE.match?(s)

      s
    end

    def normalize_stream_kinds(kinds)
      return nil if kinds.nil?

      raw_list = case kinds
                 when String, Symbol
                   kinds.to_s.split(",")
                 when Array
                   kinds
                 else
                   raise ArgumentError, "kinds must be a String, Symbol, or Array of stream event kinds"
                 end
      raise ArgumentError, "kinds must not be empty" if raw_list.empty?

      normalized = []
      raw_list.each do |entry|
        unless entry.is_a?(String) || entry.is_a?(Symbol)
          raise ArgumentError, "kinds entries must be strings or symbols"
        end

        token = entry.to_s.strip.downcase
        unless STREAM_KIND_RE.match?(token)
          raise ArgumentError, "invalid stream event kind (must match [a-z][a-z0-9_]{0,63})"
        end

        normalized << token
      end
      normalized.uniq.join(",")
    end

    # Incremental, byte-bounded Server-Sent Events parser isolated from socket I/O.
    class SseParser
      def initialize(max_line_bytes:, max_event_bytes:)
        @max_line_bytes = max_line_bytes
        @max_event_bytes = max_event_bytes
        @line_buf = String.new(encoding: Encoding::BINARY)
        @event_name = nil
        @event_name_bytes = 0
        @event_id = nil
        @event_id_bytes = 0
        @data_lines = []
        @data_bytes = 0
      end

      def feed(chunk, &on_event)
        bin = chunk.b
        offset = 0
        total = bin.bytesize
        while offset < total
          nl = bin.index("\n", offset)
          if nl
            seg_len = nl - offset
            if @line_buf.bytesize + seg_len > @max_line_bytes
              raise Lupum::StreamError, "SSE line exceeded max_line_bytes (#{@max_line_bytes})"
            end

            segment = bin.byteslice(offset, seg_len)
            if @line_buf.empty?
              process_line(segment, &on_event)
            else
              @line_buf << segment
              full_line = @line_buf
              @line_buf = String.new(encoding: Encoding::BINARY)
              process_line(full_line, &on_event)
            end
            offset = nl + 1
          else
            rem_len = total - offset
            if @line_buf.bytesize + rem_len > @max_line_bytes
              raise Lupum::StreamError, "SSE line exceeded max_line_bytes (#{@max_line_bytes})"
            end

            @line_buf << bin.byteslice(offset, rem_len)
            offset = total
          end
        end
      end

      private

      def check_event_budget!(event_bytes: @event_name_bytes, id_bytes: @event_id_bytes, data_bytes: @data_bytes)
        if event_bytes + id_bytes + data_bytes > @max_event_bytes
          raise Lupum::StreamError, "SSE event exceeded max_event_bytes (#{@max_event_bytes})"
        end
      end

      def process_line(raw_line, &on_event)
        line = raw_line.end_with?("\r") ? raw_line.byteslice(0, raw_line.bytesize - 1) : raw_line
        if line.empty?
          dispatch_event(&on_event)
          return
        end
        return if line.getbyte(0) == 58 # ':' comment

        colon = line.index(":")
        if colon
          field = line.byteslice(0, colon)
          value = line.byteslice(colon + 1, line.bytesize - colon - 1)
          value = value.byteslice(1, value.bytesize - 1) if value.getbyte(0) == 32
        else
          field = line
          value = String.new(encoding: Encoding::BINARY)
        end

        case field
        when "event"
          decoded = value.dup.force_encoding(Encoding::UTF_8).scrub("?")
          new_bytes = decoded.empty? ? 0 : decoded.bytesize
          check_event_budget!(event_bytes: new_bytes)
          @event_name = decoded.empty? ? nil : decoded
          @event_name_bytes = new_bytes
        when "id"
          unless value.include?("\x00")
            decoded = value.dup.force_encoding(Encoding::UTF_8).scrub("?")
            new_bytes = decoded.bytesize
            check_event_budget!(id_bytes: new_bytes)
            @event_id = decoded
            @event_id_bytes = new_bytes
          end
        when "data"
          added = value.bytesize + (@data_lines.empty? ? 0 : 1)
          check_event_budget!(data_bytes: @data_bytes + added)
          @data_lines << value
          @data_bytes += added
        end
      end

      def dispatch_event
        if @data_lines.empty?
          @event_name = nil
          @event_name_bytes = 0
          @event_id = nil
          @event_id_bytes = 0
          return
        end

        raw_data = @data_lines.join("\n").force_encoding(Encoding::UTF_8).scrub("?")
        ev = {
          event: @event_name || "message",
          id: @event_id,
          data: raw_data,
          payload: parse_sse_json(raw_data)
        }
        @event_name = nil
        @event_name_bytes = 0
        @event_id = nil
        @event_id_bytes = 0
        @data_lines.clear
        @data_bytes = 0
        yield ev
      end

      def parse_sse_json(text)
        stripped = text.lstrip
        return nil unless stripped.start_with?("{", "[")

        parsed = JSON.parse(text)
        parsed.is_a?(Hash) || parsed.is_a?(Array) ? parsed : nil
      rescue JSON::ParserError, EncodingError, ArgumentError
        nil
      end
    end
    private_constant :SseParser

    def read_bounded_body(resp, max_bytes)
      buf = String.new(encoding: Encoding::BINARY)
      catch(:lupum_bounded_body_done) do
        resp.read_body do |chunk|
          bin = chunk.b
          remaining = max_bytes - buf.bytesize
          if remaining <= 0
            throw(:lupum_bounded_body_done)
          elsif bin.bytesize >= remaining
            buf << bin.byteslice(0, remaining)
            throw(:lupum_bounded_body_done)
          else
            buf << bin
          end
        end
      end
      buf
    end

    def normalize_spoor_floor(floor)
      return nil if floor.nil?
      raise ArgumentError, "spoor_floor must be a Hash" unless floor.is_a?(Hash)

      normalized = {}
      floor.each do |raw_key, value|
        unless raw_key.is_a?(String) || raw_key.is_a?(Symbol)
          raise ArgumentError, "spoor_floor keys must be strings or symbols"
        end

        key = raw_key.to_s
        unless SPOOR_FLOOR_KEYS.include?(key)
          raise ArgumentError, "unknown spoor_floor field; expected only confidentiality, integrity, and optional sources"
        end
        raise ArgumentError, "duplicate spoor_floor field" if normalized.key?(key)

        normalized[key] = value
      end

      conf_raw = normalized["confidentiality"]
      unless conf_raw.is_a?(String) || conf_raw.is_a?(Symbol)
        raise ArgumentError, "spoor_floor.confidentiality must be a string or symbol"
      end
      conf = conf_raw.to_s
      unless SPOOR_CONFIDENTIALITIES.include?(conf)
        raise ArgumentError, "spoor_floor.confidentiality must be one of: #{SPOOR_CONFIDENTIALITIES.join(', ')}"
      end

      integ_raw = normalized["integrity"]
      unless integ_raw.is_a?(String) || integ_raw.is_a?(Symbol)
        raise ArgumentError, "spoor_floor.integrity must be a string or symbol"
      end
      integ = integ_raw.to_s
      unless SPOOR_INTEGRITIES.include?(integ)
        raise ArgumentError, "spoor_floor.integrity must be one of: #{SPOOR_INTEGRITIES.join(', ')}"
      end

      sources = []
      if normalized.key?("sources") && !normalized["sources"].nil?
        raw_sources = normalized["sources"]
        raise ArgumentError, "spoor_floor.sources must be an Array" unless raw_sources.is_a?(Array)

        raw_sources.each do |entry|
          unless entry.is_a?(Integer) && entry >= 0 && entry < MAX_SPOOR_SOURCES
            raise ArgumentError, "spoor_floor.sources entries must be integers in 0..127"
          end

          sources << entry
        end
      end

      {
        confidentiality: conf,
        integrity: integ,
        sources: sources.uniq.sort
      }
    end

    def normalize_eval_case_spoor(entry)
      return entry unless entry.is_a?(Hash)

      has_sym = entry.key?(:spoor_floor)
      has_str = entry.key?("spoor_floor")
      return entry unless has_sym || has_str
      raise ArgumentError, "duplicate spoor_floor field in eval case" if has_sym && has_str

      raw_floor = has_sym ? entry[:spoor_floor] : entry["spoor_floor"]
      copy = entry.dup
      copy.delete(:spoor_floor)
      copy.delete("spoor_floor")
      normalized = normalize_spoor_floor(raw_floor)
      copy[:spoor_floor] = normalized unless normalized.nil?
      copy
    end

    def spoor_floor_headers(floor)
      return nil if floor.nil?

      headers = {
        "X-Lupum-Spoor-Confidentiality" => floor[:confidentiality],
        "X-Lupum-Spoor-Integrity" => floor[:integrity]
      }
      headers["X-Lupum-Spoor-Sources"] = floor[:sources].join(",") unless floor[:sources].empty?
      headers
    end

    def apply_headers(req)
      req["Accept"] = "application/json"
      req["User-Agent"] = @user_agent
      req["Authorization"] = "Bearer #{@bearer_token}" if @bearer_token
    end

    def perform_json(uri, req)
      JSON.parse(perform_raw(uri, req))
    end

    def perform_raw(uri, req)
      http = Net::HTTP.new(uri.host, uri.port)
      http.use_ssl = uri.scheme == "https"
      http.open_timeout = @open_timeout
      http.read_timeout = @read_timeout
      http.max_retries = 0
      resp = http.request(req)
      code = resp.code.to_i
      unless code.between?(200, 299)
        raise Lupum::ApiError.new(
          code,
          resp.message,
          resp.body,
          request_id: resp["x-lupum-request-id"],
          redact_secret: @bearer_token
        )
      end

      resp.body
    end
  end
end
