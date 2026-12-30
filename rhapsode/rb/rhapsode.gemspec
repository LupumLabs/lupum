# frozen_string_literal: true

# Run `gem build rb/rhapsode.gemspec` from the repository root. The gem keeps the
# repository's layout, so the crate's path dependencies resolve unchanged.
root = File.expand_path("..", __dir__)

Gem::Specification.new do |spec|
  spec.name = "rhapsode"
  spec.version = File.read("#{__dir__}/Cargo.toml")[/^version = "(.+)"$/, 1]
  spec.summary = "Replicated text, multi-value registers, observed sets and maps"
  spec.description = "Edit replicas independently, exchange immutable bytes and converge. " \
                     "Backed by Rust and compiled on installation."
  spec.authors = ["Lupum"]
  spec.email = ["hello@lupum.io"]
  spec.homepage = "https://lupum.io"
  spec.licenses = %w[MIT Apache-2.0]
  spec.metadata = {
    "rubygems_mfa_required" => "true",
    "homepage_uri" => "https://lupum.io",
    "source_code_uri" => "https://github.com/LupumLabs/lupum",
    "documentation_uri" => "https://lupum.io/docs/"
  }
  spec.required_ruby_version = ">= 4.0"
  spec.requirements = ["Rust 1.98 or newer with Cargo", "libclang"]

  spec.files = Dir.glob(%w[
    Cargo.toml LICENSE-APACHE LICENSE-MIT src/**/*.rs
    rhapsody/Cargo.toml rhapsody/src/**/*.rs
    rb/Cargo.lock rb/Cargo.toml rb/README.md rb/lib/**/*.rb rb/src/**/*.rs
  ], base: root)
  spec.require_paths = ["rb/lib"]
  spec.extensions = ["rb/Cargo.toml"]
  spec.extra_rdoc_files = ["rb/README.md"]
  spec.rdoc_options = ["--main", "rb/README.md"]
end
