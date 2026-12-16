# frozen_string_literal: true

require "digest"

module Lupum
  # SRE multi-window SLO error-budget and burn-rate evaluator.
  module Ops
    module_function

    def evaluate_slo(service:, slo_target:, short_window_error_rate:, long_window_error_rate:, total_requests:, failed_requests:, window_days: 30.0)
      svc = service.to_s.strip
      raise Lupum::Error, "service must not be empty" if svc.empty?
      raise Lupum::Error, "slo_target must be strictly within (0.5, 1.0)" unless slo_target > 0.5 && slo_target < 1.0
      raise Lupum::Error, "failed_requests cannot exceed total_requests" if failed_requests > total_requests

      allowed = 1.0 - slo_target.to_f
      observed = total_requests.zero? ? 0.0 : failed_requests.to_f / total_requests.to_f
      consumed = (observed / allowed).clamp(0.0, 10.0)
      remaining_pct = ((1.0 - consumed) * 100.0).clamp(0.0, 100.0)

      fast_burn = short_window_error_rate.to_f / allowed
      slow_burn = long_window_error_rate.to_f / allowed
      tte_hours = fast_burn > 0.0 ? (((window_days.to_f * 24.0) * (remaining_pct / 100.0)) / fast_burn).round(2) : nil

      severity, rec = if (fast_burn >= 14.4 && slow_burn >= 6.0) || remaining_pct <= 0.0
                        ["page_critical", "Page on-call immediately, freeze non-emergency deploys, and engage fallback routes."]
                      elsif fast_burn >= 3.0 || slow_burn >= 2.0 || remaining_pct < 25.0
                        ["ticket", "Open high-priority reliability ticket and inspect upstream latency/error logs."]
                      else
                        ["ok", "Error budget healthy; normal release velocity permitted."]
                      end

      {
        service: svc,
        slo_target: slo_target.to_f,
        allowed_error_budget_fraction: allowed.round(6),
        observed_error_rate: observed.round(6),
        error_budget_remaining_pct: remaining_pct.round(2),
        fast_burn_rate: fast_burn.round(2),
        slow_burn_rate: slow_burn.round(2),
        time_to_exhaustion_hours: tte_hours,
        severity: severity,
        recommendation: rec,
        report_sha256: Digest::SHA256.hexdigest("lupum.ops.slo.v1|#{svc}|#{slo_target}|#{observed}|#{severity}")
      }
    end
  end
end
