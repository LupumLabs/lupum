# frozen_string_literal: true

require "digest"

module Lupum
  # Bounded CSV ETL profiler, SQL-style group-by aggregator, and SHA-256 PII
  # pseudonymizer.
  module Tabular
    MAX_BYTES = 512 * 1024
    MAX_ROWS = 5_000

    module_function

    def analyze_csv(csv_text, group_by: nil, metric_column: nil, filter_equals: nil, anonymize_columns: [], salt: "lupum-pii-v1")
      raise Lupum::Error, "csv must not be empty" if csv_text.to_s.strip.empty?
      raise Lupum::Error, "csv exceeds #{MAX_BYTES} bytes" if csv_text.bytesize > MAX_BYTES

      load_csv
      rows = CSV.parse(csv_text)
      raise Lupum::Error, "csv must include a header row" if rows.empty?

      headers = rows.first.map { |h| h.to_s.strip }
      data_rows = rows.drop(1)
      raise Lupum::Error, "csv exceeds #{MAX_ROWS} rows" if data_rows.length > MAX_ROWS

      matched = if filter_equals && filter_equals.length == 2
                  col_idx = headers.index(filter_equals[0].to_s)
                  raise Lupum::Error, "unknown filter column `#{filter_equals[0]}`" unless col_idx

                  target = filter_equals[1].to_s
                  data_rows.select { |r| r[col_idx].to_s.strip == target }
                else
                  data_rows
                end

      columns = headers.each_with_index.map { |name, idx| profile_column(name, matched.map { |r| r[idx].to_s.strip }) }

      groups = []
      if group_by && !group_by.to_s.strip.empty?
        g_idx = headers.index(group_by.to_s.strip)
        raise Lupum::Error, "unknown group_by column `#{group_by}`" unless g_idx

        m_idx = metric_column && !metric_column.to_s.strip.empty? ? headers.index(metric_column.to_s.strip) : nil
        raise Lupum::Error, "unknown metric_column `#{metric_column}`" if metric_column && !metric_column.to_s.strip.empty? && !m_idx

        buckets = Hash.new { |h, k| h[k] = [] }
        matched.each { |r| buckets[r[g_idx].to_s.strip] << r }

        groups = buckets.keys.sort.map do |key|
          bucket = buckets[key]
          entry = { group_key: key, count: bucket.length }
          if m_idx
            nums = bucket.map { |r| parse_float(r[m_idx].to_s.strip) }.compact
            unless nums.empty?
              entry[:sum] = nums.sum.round(4)
              entry[:avg] = (nums.sum / nums.length.to_f).round(4)
              entry[:min] = nums.min.round(4)
              entry[:max] = nums.max.round(4)
            end
          end
          entry
        end
      end

      anon_set = Array(anonymize_columns).map { |c| c.to_s.strip }.reject(&:empty?)
      anon_indices = anon_set.map { |c| headers.index(c) }.compact
      preview_csv = CSV.generate do |out|
        out << headers
        matched.first(10).each do |row|
          out << row.each_with_index.map do |val, idx|
            if anon_indices.include?(idx) && !val.to_s.strip.empty?
              "anon_#{Digest::SHA256.hexdigest("#{salt}:#{val.to_s.strip}")[0, 12]}"
            else
              val
            end
          end
        end
      end

      {
        total_rows: data_rows.length,
        matched_rows: matched.length,
        columns: columns,
        groups: groups,
        anonymized_columns: anon_set,
        anonymized_preview_csv: preview_csv,
        dataset_sha256: Digest::SHA256.hexdigest(csv_text)
      }
    end

    # Loaded on first use: since Ruby 3.4 Bundler hides `csv` unless the Gemfile names it, and the
    # rest of the SDK does not need it.
    def load_csv
      require "csv"
    rescue LoadError => e
      raise unless e.path == "csv"

      raise Lupum::Error, 'Lupum::Tabular needs the csv gem: add `gem "csv"` to your Gemfile'
    end
    private_class_method :load_csv

    def profile_column(name, values)
      non_null = values.reject(&:empty?)
      null_count = values.length - non_null.length
      inferred = infer_type(non_null)
      prof = {
        name: name,
        inferred_type: inferred,
        non_null_count: non_null.length,
        null_count: null_count,
        distinct_count: non_null.uniq.length
      }
      if %w[integer float].include?(inferred) && !non_null.empty?
        nums = non_null.map(&:to_f)
        prof[:min] = nums.min.round(4)
        prof[:max] = nums.max.round(4)
        prof[:mean] = (nums.sum / nums.length.to_f).round(4)
      end
      prof
    end
    private_class_method :profile_column

    def infer_type(non_null)
      return "empty" if non_null.empty?
      return "boolean" if non_null.all? { |v| %w[true false].include?(v.downcase) }
      return "integer" if non_null.all? { |v| /\A[+-]?\d+\z/.match?(v) }
      return "float" if non_null.all? { |v| !parse_float(v).nil? }

      "string"
    end
    private_class_method :infer_type

    def parse_float(str)
      Float(str)
    rescue ArgumentError, TypeError
      nil
    end
    private_class_method :parse_float
  end
end
