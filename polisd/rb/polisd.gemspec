# frozen_string_literal: true

require_relative "lib/polisd/version"

Gem::Specification.new do |spec|
  spec.name = "polisd"
  spec.version = Polisd::VERSION
  spec.authors = ["Will"]
  spec.email = ["will@lupum.io"]

  spec.summary = "Pure-Ruby SDK for polisd, LUPUM's local-first coordination wire protocol and private Unix-socket client"
  spec.description = <<~DESC.strip
    Pure-Ruby SDK for the Polis Daemon (polisd), LUPUM's local-first
    coordination wire protocol and client (https://lupum.io/). Implements
    canonical polis.local.v2 validation, encoding, correlated reply decoding,
    and the private UnixDoor socket client over Ruby stdlib UNIXSocket with
    zero native compilation dependencies.
  DESC
  spec.homepage = "https://lupum.io"
  spec.licenses = ["MIT", "Apache-2.0"]
  spec.required_ruby_version = ">= 3.3.0"

  spec.metadata = {
    "homepage_uri" => "https://lupum.io",
    "source_code_uri" => "https://github.com/LupumLabs/lupum",
    "documentation_uri" => "https://docs.rs/polisd",
    "bug_tracker_uri" => "https://github.com/LupumLabs/lupum/issues"
  }

  spec.files = Dir.glob("lib/**/*") + %w[README.md LICENSE-MIT LICENSE-APACHE polisd.gemspec]
  spec.require_paths = ["lib"]
end
