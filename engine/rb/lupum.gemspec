# frozen_string_literal: true

require_relative "lib/lupum/version"

Gem::Specification.new do |spec|
  spec.name = "lupum"
  spec.version = Lupum::VERSION
  spec.authors = ["ALMANACULUM LLC"]
  spec.email = ["hello@lupum.io"]

  spec.summary = "LUPUM Ruby SDK for deterministic AI routing, capability-gated plugins, cybersecurity masking, SLSA/SBOM, ETL, BM25 search, and SRE ops"
  spec.description = <<~DESC.strip
    LUPUM zero-dependency Ruby SDK and offline engineering toolkit (https://lupum.io/).
    Provides a typed HTTP client covering core routing, autopilot reconciliation,
    plugin, diagnostics, security, attestation, ETL, search, and ops endpoints of
    the 111-path / 116-operation LUPUM gateway API, plus offline deterministic
    modules for Wolfgang cybersecurity secret masking and exploit scanning,
    HMAC-SHA256 SLSA provenance attestation and CycloneDX 1.5 SBOM generation
    (Gemfile.lock, Cargo.toml, package.json), CSV ETL with PII pseudonymization,
    Wolfgang-masked Okapi BM25 RAG search, and SRE multi-window SLO burn-rate
    evaluation.
  DESC
  spec.homepage = "https://lupum.io"
  spec.licenses = ["MIT", "Apache-2.0"]
  spec.required_ruby_version = ">= 2.6.0"

  spec.metadata = {
    "homepage_uri" => "https://lupum.io",
    "source_code_uri" => "https://github.com/LupumLabs/lupum",
    "documentation_uri" => "https://lupum.io/docs/",
    "changelog_uri" => "https://github.com/LupumLabs/lupum/releases/tag/v0.1.3",
    "bug_tracker_uri" => "https://github.com/LupumLabs/lupum/issues"
  }

  spec.files = Dir.glob("{lib,exe}/**/*") + %w[README.md LICENSE-MIT LICENSE-APACHE lupum.gemspec]
  spec.bindir = "exe"
  spec.executables = ["lupum-rb"]
  spec.require_paths = ["lib"]
end
