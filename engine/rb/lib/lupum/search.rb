# frozen_string_literal: true

require "digest"

module Lupum
  # Stateful Okapi BM25 full-text and RAG search index with automatic Wolfgang
  # credential masking on document ingest.
  module Search
    BM25_K1 = 1.2
    BM25_B = 0.75
    STOPWORDS = %w[the and for with that this from into are was].freeze

    class Index
      def initialize
        @docs = {}
      end

      # Indexes a document after scrubbing sensitive credentials with Wolfgang.
      def index_document(id:, title:, body:, tags: [])
        doc_id = id.to_s.strip
        raise Lupum::Error, "invalid document id" unless /\A[A-Za-z0-9._\-]{1,96}\z/.match?(doc_id)
        raise Lupum::Error, "title must not be empty" if title.to_s.strip.empty?
        raise Lupum::Error, "body must not be empty" if body.to_s.strip.empty?

        wg = Lupum::Wolfgang.inspect_text(body.to_s, mask_sensitive: true, prompt_injection: :off, exploit_scan: :off)
        clean_body = wg[:sanitized_text]
        norm_tags = Array(tags).map { |t| t.to_s.strip.downcase }.reject(&:empty?).uniq.sort

        tf = Hash.new(0.0)
        tokenize(title.to_s).each { |tok| tf[tok] += 2.0 }
        tokenize(clean_body).each { |tok| tf[tok] += 1.0 }
        norm_tags.each { |t| tokenize(t).each { |tok| tf[tok] += 1.5 } }

        replaced = @docs.key?(doc_id)
        @docs[doc_id] = {
          id: doc_id,
          title: title.to_s.strip,
          body: clean_body,
          tags: norm_tags,
          tf: tf,
          len: [tf.values.sum, 1.0].max,
          body_sha256: Digest::SHA256.hexdigest(clean_body)
        }

        {
          id: doc_id,
          replaced: replaced,
          wolfgang_redactions: wg[:redactions].length,
          total_docs: @docs.length,
          body_sha256: @docs[doc_id][:body_sha256]
        }
      end

      # Queries the index using exact Okapi BM25 ranking and optional tag filtering.
      def query(query_text, tag: nil, top_k: 5)
        terms = tokenize(query_text.to_s).uniq.sort
        raise Lupum::Error, "query must contain at least one token (len >= 2)" if terms.empty?

        tag_norm = tag && !tag.to_s.strip.empty? ? tag.to_s.strip.downcase : nil
        candidates = @docs.values.select { |d| tag_norm.nil? || d[:tags].include?(tag_norm) }
        n = candidates.length
        avg_dl = n.zero? ? 1.0 : candidates.map { |d| d[:len] }.sum / n.to_f

        idf = {}
        terms.each do |term|
          df = candidates.count { |d| d[:tf].key?(term) }
          idf[term] = n.zero? ? 0.0 : Math.log(1.0 + ((n - df + 0.5) / (df + 0.5)))
        end

        scored = []
        candidates.each do |doc|
          score = 0.0
          matched = []
          terms.each do |term|
            next unless doc[:tf].key?(term)

            f = doc[:tf][term]
            denom = f + BM25_K1 * (1.0 - BM25_B + BM25_B * (doc[:len] / avg_dl))
            score += idf[term] * ((f * (BM25_K1 + 1.0)) / denom)
            matched << term
          end
          scored << [score, doc, matched] if !matched.empty? && score > 0.0
        end

        scored.sort_by! { |score, doc, _| [-score, doc[:id]] }
        hits = scored.first(top_k.to_i.clamp(1, 25)).map do |score, doc, matched|
          {
            id: doc[:id],
            title: doc[:title],
            tags: doc[:tags],
            score: score.round(4),
            matched_terms: matched,
            snippet: doc[:body][0, 180],
            body_sha256: doc[:body_sha256]
          }
        end

        { query: query_text.to_s, query_terms: terms, searched_docs: n, hits: hits }
      end

      private

      def tokenize(text)
        text.downcase.scan(/[a-z0-9]{2,}/).reject { |tok| STOPWORDS.include?(tok) }
      end
    end
  end
end
