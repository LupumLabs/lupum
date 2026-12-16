# frozen_string_literal: true

require "digest"
require "json"
require "openssl"

module Lupum
  # Cryptographic SLSA-style HMAC-SHA256 provenance attestation, SHA-256 binary
  # Merkle inclusion proofs, and CycloneDX 1.5 JSON SBOM extraction.
  module Attest
    DEFAULT_BUILDER_ID = "https://lupum.io/builders/ruby-v1"
    ENVELOPE_SCHEMA = "lupum.slsa.provenance.v1"

    module_function

    # Signs a canonical provenance envelope using HMAC-SHA256 and builds a SHA-256
    # Merkle inclusion proof for the subject digest.
    def sign(subject_name:, subject_payload:, signing_key:, builder_id: DEFAULT_BUILDER_ID, materials: [])
      name = subject_name.to_s.strip
      raise Lupum::Error, "subject_name must not be empty" if name.empty?
      raise Lupum::Error, "subject_payload must not be empty" if subject_payload.to_s.empty?
      raise Lupum::Error, "signing_key must not be empty" if signing_key.to_s.empty?

      subject_sha256 = Digest::SHA256.hexdigest(subject_payload.to_s)
      leaves = [subject_sha256] + Array(materials).map { |m| Digest::SHA256.hexdigest(m.to_s) }
      root, proof = build_merkle_tree(leaves)

      canonical = canonical_signing_input(name, subject_sha256, builder_id.to_s, root, leaves.length)
      sig = OpenSSL::HMAC.hexdigest("SHA256", signing_key.to_s, canonical)

      {
        schema: ENVELOPE_SCHEMA,
        subject_name: name,
        subject_sha256: subject_sha256,
        builder_id: builder_id.to_s,
        materials_merkle_root: root,
        subject_merkle_proof: proof,
        leaf_count: leaves.length,
        signature_hmac_sha256: sig
      }
    end

    # Verifies a provenance envelope fail-closed (digest, Merkle proof, constant-time HMAC).
    def verify(subject_payload:, envelope:, signing_key:)
      env = stringify_keys(envelope)
      computed_sha = Digest::SHA256.hexdigest(subject_payload.to_s)
      digest_ok = secure_compare(computed_sha, env["subject_sha256"].to_s)

      proof_steps = Array(env["subject_merkle_proof"]).map { |s| stringify_keys(s) }
      merkle_ok = verify_merkle_proof(env["subject_sha256"].to_s, proof_steps, env["materials_merkle_root"].to_s)

      canonical = canonical_signing_input(
        env["subject_name"].to_s,
        env["subject_sha256"].to_s,
        env["builder_id"].to_s,
        env["materials_merkle_root"].to_s,
        env["leaf_count"].to_i
      )
      expected_sig = OpenSSL::HMAC.hexdigest("SHA256", signing_key.to_s, canonical)
      sig_ok = secure_compare(expected_sig, env["signature_hmac_sha256"].to_s)

      valid = digest_ok && merkle_ok && sig_ok
      detail = if valid
                 "attestation verified: subject digest, Merkle inclusion proof, and HMAC-SHA256 signature all match"
               else
                 reasons = []
                 reasons << "subject digest mismatch" unless digest_ok
                 reasons << "Merkle inclusion proof invalid" unless merkle_ok
                 reasons << "HMAC-SHA256 signature invalid" unless sig_ok
                 "attestation rejected: #{reasons.join(', ')}"
               end

      {
        valid: valid,
        subject_digest_match: digest_ok,
        merkle_proof_valid: merkle_ok,
        signature_valid: sig_ok,
        detail: detail
      }
    end

    # Extracts a CycloneDX 1.5 JSON SBOM from Gemfile.lock, Cargo.toml, or package.json.
    def generate_sbom(filename:, content:)
      fname = filename.to_s.strip
      raise Lupum::Error, "filename must not be empty" if fname.empty?
      raise Lupum::Error, "manifest content must not be empty" if content.to_s.strip.empty?

      root_pkg = File.basename(fname)
      root_license = nil
      components = []

      lower = fname.downcase
      if lower.end_with?("gemfile.lock")
        root_pkg = "ruby-bundle"
        in_specs = false
        content.each_line do |line|
          if line.strip == "specs:"
            in_specs = true
            next
          end
          in_specs = false if in_specs && !line.start_with?(" ") && !line.strip.empty?
          next unless in_specs

          if (m = line.match(/\A {4}([A-Za-z0-9_.\-]+) \(([^)]+)\)\s*\z/))
            components << { name: m[1], version: m[2], purl: "pkg:gem/#{m[1]}@#{m[2]}", scope: "required" }
          end
        end
      elsif lower.end_with?("package.json")
        parsed = JSON.parse(content)
        root_pkg = parsed["name"].to_s unless parsed["name"].to_s.empty?
        root_license = parsed["license"].to_s unless parsed["license"].to_s.empty?
        { "dependencies" => "required", "devDependencies" => "dev" }.each do |sec, scope|
          next unless parsed[sec].is_a?(Hash)

          parsed[sec].sort.each do |k, v|
            ver = v.to_s.sub(/\A[\^~>=< ]+/, "")
            components << { name: k, version: v.to_s, purl: "pkg:npm/#{k}@#{ver}", scope: scope }
          end
        end
      elsif lower.end_with?("cargo.toml")
        section = ""
        content.each_line do |line|
          trimmed = line.strip
          next if trimmed.empty? || trimmed.start_with?("#")

          if (m = trimmed.match(/\A\[([^\]]+)\]\z/))
            section = m[1].strip
            next
          end
          if section == "package"
            root_pkg = Regexp.last_match(1) if trimmed =~ /\Aname\s*=\s*"([^"]+)"/
            root_license = Regexp.last_match(1) if trimmed =~ /\Alicense\s*=\s*"([^"]+)"/
          elsif %w[dependencies dev-dependencies].include?(section)
            if (m = trimmed.match(/\A([A-Za-z0-9_\-]+)\s*=\s*(.+)\z/))
              dep_name = m[1]
              rhs = m[2]
              ver = if (vm = rhs.match(/\A"([^"]+)"/))
                      vm[1]
                    elsif (vm = rhs.match(/version\s*=\s*"([^"]+)"/))
                      vm[1]
                    else
                      "workspace"
                    end
              scope = section == "dev-dependencies" ? "dev" : "required"
              components << { name: dep_name, version: ver, purl: "pkg:cargo/#{dep_name}@#{ver}", scope: scope }
            end
          end
        end
      else
        raise Lupum::Error, "unsupported manifest `#{fname}` (expected Gemfile.lock, Cargo.toml, or package.json)"
      end

      doc = {
        bomFormat: "CycloneDX",
        specVersion: "1.5",
        source_manifest: fname,
        root_package: root_pkg,
        root_license: root_license,
        components: components
      }
      doc[:sbom_sha256] = Digest::SHA256.hexdigest(JSON.generate(doc))
      doc
    end

    def canonical_signing_input(name, subject_sha, builder_id, root, leaf_count)
      "#{ENVELOPE_SCHEMA}|#{name}|#{subject_sha}|#{builder_id}|#{root}|#{leaf_count}"
    end
    private_class_method :canonical_signing_input

    def build_merkle_tree(leaves)
      level = leaves.dup
      idx = 0
      proof = []
      while level.length > 1
        next_level = []
        i = 0
        while i < level.length
          left = level[i]
          right = level[i + 1] || left
          if i == idx
            proof << { sibling_sha256: right, sibling_on_right: true }
          elsif i + 1 == idx
            proof << { sibling_sha256: left, sibling_on_right: false }
          end
          next_level << Digest::SHA256.hexdigest("#{left}:#{right}")
          i += 2
        end
        idx /= 2
        level = next_level
      end
      [level.first, proof]
    end
    private_class_method :build_merkle_tree

    def verify_merkle_proof(leaf_sha, proof_steps, expected_root)
      cur = leaf_sha
      proof_steps.each do |step|
        sib = step["sibling_sha256"].to_s
        cur = if step["sibling_on_right"]
                Digest::SHA256.hexdigest("#{cur}:#{sib}")
              else
                Digest::SHA256.hexdigest("#{sib}:#{cur}")
              end
      end
      secure_compare(cur, expected_root)
    end
    private_class_method :verify_merkle_proof

    def secure_compare(a, b)
      return false unless a.bytesize == b.bytesize

      diff = 0
      a.bytes.zip(b.bytes) { |x, y| diff |= (x ^ y) }
      diff.zero?
    end
    private_class_method :secure_compare

    def stringify_keys(hash)
      return {} unless hash.is_a?(Hash)

      hash.each_with_object({}) { |(k, v), acc| acc[k.to_s] = v }
    end
    private_class_method :stringify_keys
  end
end
