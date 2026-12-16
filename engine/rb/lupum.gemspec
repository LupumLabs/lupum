# frozen_string_literal: true

require_relative "lib/lupum/version"

Gem::Specification.new do |spec|
  spec.name = "lupum"
  spec.version = Lupum::VERSION
  spec.authors = ["ALMANACULUM LLC"]
  spec.email = ["hello@lupum.io"]

  spec.summary = "Deterministic AI model-routing client, cybersecurity masking, SLSA attestation/SBOM, ETL, BM25 search, and SRE ops for Lupum"
  spec.description = <<~DESC.strip
    Official Ruby SDK and offline toolkit for Lupum (https://lupum.io/).
    Provides a zero-dependency HTTP client for the 55-endpoint Lupum gateway API
    plus offline deterministic modules for Wolfgang cybersecurity secret masking
    and exploit scanning, HMAC-SHA256 SLSA provenance attestation and CycloneDX 1.5
    SBOM generation (Gemfile.lock, Cargo.toml, package.json), CSV ETL with PII
    pseudonymization, Wolfgang-masked Okapi BM25 RAG search, and SRE multi-window
    SLO burn-rate evaluation.
  DESC
  spec.homepage = "https://lupum.io"
  spec.licenses = ["MIT", "Apache-2.0"]
  spec.required_ruby_version = ">= 2.6.0"

  spec.metadata = {
    "homepage_uri" => "https://lupum.io",
    "source_code_uri" => "https://github.com/LupumLabs/lupum",
    "documentation_uri" => "https://lupum.io/docs/",
    "changelog_uri" => "https://github.com/LupumLabs/lupum/releases/tag/v0.1.1",
    "bug_tracker_uri" => "https://github.com/LupumLabs/lupum/issues"
  }

  spec.files = Dir.glob("{lib,exe}/**/*") + %w[README.md LICENSE-MIT LICENSE-APACHE lupum.gemspec]
  spec.bindir = "exe"
  spec.executables = ["lupum-rb"]
  spec.require_paths = ["lib"]
end
