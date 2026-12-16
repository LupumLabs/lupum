# frozen_string_literal: true

require "json"
require "net/http"
require "uri"

module Lupum
  # Zero-dependency stdlib Net::HTTP client for hosted (https://lupum.io/api)
  # or local (http://127.0.0.1:8080) Lupum gateways.
  class Client
    DEFAULT_BASE_URL = "https://lupum.io/api"

    attr_reader :base_url, :open_timeout, :read_timeout

    def initialize(base_url: ENV.fetch("LUPUM_URL", DEFAULT_BASE_URL), open_timeout: 5, read_timeout: 30, user_agent: "lupum-ruby/#{Lupum::VERSION}")
      @base_url = base_url.to_s.sub(%r{/+\z}, "")
      @open_timeout = open_timeout
      @read_timeout = read_timeout
      @user_agent = user_agent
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

    def send_message(session_id:, request_id:, messages:, task_group: "default", verifiers: ["non-empty-response"], route_hint: nil)
      payload = {
        session_id: session_id,
        request_id: request_id,
        task_group: task_group,
        verifiers: verifiers,
        messages: messages
      }
      payload[:route_hint] = route_hint if route_hint
      post_json("/v1/messages", payload)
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
      req["Accept"] = "application/json"
      req["User-Agent"] = @user_agent
      perform_json(uri, req)
    end

    def post_json(path, body)
      uri = URI.parse("#{@base_url}#{path}")
      req = Net::HTTP::Post.new(uri)
      req["Content-Type"] = "application/json"
      req["Accept"] = "application/json"
      req["User-Agent"] = @user_agent
      req.body = JSON.generate(body)
      perform_json(uri, req)
    end

    private

    def perform_json(uri, req)
      http = Net::HTTP.new(uri.host, uri.port)
      http.use_ssl = uri.scheme == "https"
      http.open_timeout = @open_timeout
      http.read_timeout = @read_timeout
      resp = http.request(req)
      code = resp.code.to_i
      unless code.between?(200, 299)
        raise Lupum::ApiError.new(code, resp.message, resp.body)
      end

      JSON.parse(resp.body)
    end
  end
end
