def nonempty_string: type == "string" and length > 0;
# The closed-schema law: an object carries exactly the known keys; an
# unrecognized field is how an overclaim rides past the vocabulary law.
def closed($allowed): type == "object" and ((keys - $allowed) == []);
def unique_by_field($field):
  (map(.[$field]) | length) == (map(.[$field]) | unique | length);
def member_of($values): . as $value | $values | index($value) != null;

def valid_touchpoint:
  closed(["file", "id", "kind", "needle", "sha256"]) and
  (.id | nonempty_string) and
  (.kind | member_of([
    "rust-source-root", "rust-selection-root", "generated-definition",
    "lean-external-model", "lean-definition", "lean-theorem", "rust-test",
    "rust-harness", "translation-pipeline", "source-pin"
  ])) and
  (.file | nonempty_string) and
  (.needle | nonempty_string) and
  (.sha256 | type == "string" and test("^[0-9a-f]{64}$"));

def valid_assumption:
  closed(["id", "kind", "logical_status", "statement"]) and
  (.id | nonempty_string) and
  (.kind | member_of([
    "translation-adequacy", "translation-repair",
    "foreign-observational-conformance", "execution-envelope",
    "client-encapsulation"
  ])) and
  (.logical_status == "assumed") and
  (.statement | nonempty_string);

def valid_evidence($clause_ids; $assumption_ids; $touchpoint_ids):
  closed(["corroboration_status", "id", "independence", "result",
    "supports_assumptions", "supports_clauses", "touchpoints", "type"]) and
  (.independence | closed(["class", "rationale"])) and
  (.id | nonempty_string) and
  (.type | nonempty_string) and
  (.supports_clauses | type == "array") and
  (all(.supports_clauses[]; . as $id | $clause_ids | index($id) != null)) and
  (.supports_assumptions | type == "array") and
  (all(.supports_assumptions[]; . as $id | $assumption_ids | index($id) != null)) and
  ((.supports_clauses | length) + (.supports_assumptions | length) > 0) and
  (.touchpoints | type == "array" and length > 0) and
  (all(.touchpoints[]; . as $id | $touchpoint_ids | index($id) != null)) and
  (.result | member_of(["supports", "contradicts", "not-run"])) and
  (.corroboration_status |
    member_of(["current", "untested", "stale", "contradicted"])) and
  (.independence.class | nonempty_string) and
  (.independence.rationale | nonempty_string);

# Normative specification (R-166): the meet over the evidence-health
# chain contradicted < stale < untested < current, one obligation per
# required evidence id. The policy obligation is the semantic
# primitive: a missing entry is an untested obligation, never an
# absent node. Improving evidence under a fixed required set never
# worsens the result; adding a requirement never improves it.
def derived_status($required):
  .evidence as $evidence |
  if any($evidence[];
      (.id as $id | $required | index($id) != null) and
      (.result == "contradicts" or .corroboration_status == "contradicted"))
  then "contradicted"
  elif any($evidence[];
      (.id as $id | $required | index($id) != null) and
      .corroboration_status == "stale")
  then "stale"
  elif (($required - [$evidence[].id]) | length) > 0 or
      any($evidence[];
        (.id as $id | $required | index($id) != null) and
        (.result == "not-run" or .corroboration_status == "untested"))
  then "untested"
  else "current"
  end;

def valid_claim:
  . as $claim |
  closed(["assumptions", "contract", "defeaters", "evidence",
    "evidence_policy", "excluded_behaviors", "grade", "id",
    "review_history", "scope", "status", "touchpoints"]) and
  (.contract | closed(["clauses", "declaration", "version"])) and
  (all(.contract.clauses[]; closed(["id", "statement"]))) and
  (.scope | closed(["execution_envelope", "observations", "operations",
    "source_roots"])) and
  (all(.excluded_behaviors[]; closed(["id", "treatment"]))) and
  (.evidence_policy | closed(["required"])) and
  (all(.defeaters[]; closed(["action", "id", "when"]))) and
  (.status | closed(["corroboration_status", "logical_status"])) and
  (all(.review_history[]; closed(["date", "decision", "evidence_reviewed",
    "rationale", "review_seq", "touchpoint_set_sha256"]))) and
  (.id | nonempty_string) and
  (.grade | member_of([
    "abstract-model", "independent-foundational-attestation",
    "generated-model", "algorithm", "contract-relative-source",
    "representation", "differential-or-property", "compiled-binary"
  ])) and
  (.contract.declaration | nonempty_string) and
  (.contract.version | type == "number" and . >= 1 and floor == .) and
  (.contract.clauses | type == "array" and length > 0 and unique_by_field("id")) and
  (all(.contract.clauses[];
    (.id | nonempty_string) and (.statement | nonempty_string))) and
  (.scope.source_roots | type == "array" and length > 0) and
  (all(.scope.source_roots[]; nonempty_string)) and
  (.scope.operations | type == "array" and length > 0) and
  (all(.scope.operations[]; nonempty_string)) and
  (.scope.observations | type == "array" and length > 0) and
  (all(.scope.observations[]; nonempty_string)) and
  (.scope.execution_envelope | nonempty_string) and
  (.excluded_behaviors | type == "array" and length > 0 and unique_by_field("id")) and
  (all(.excluded_behaviors[];
    (.id | nonempty_string) and (.treatment | nonempty_string))) and
  (.assumptions | type == "array" and length > 0 and unique_by_field("id")) and
  (all(.assumptions[]; valid_assumption)) and
  (.touchpoints | type == "array" and length >= 5 and unique_by_field("id")) and
  (all(.touchpoints[]; valid_touchpoint)) and
  ([.assumptions[].kind] as $assumption_kinds |
   [.touchpoints[].kind] as $kinds |
    any($kinds[]; . == "rust-source-root" or . == "rust-selection-root") and
    ($kinds | index("generated-definition") != null) and
    ($kinds | index("lean-theorem") != null) and
    ($kinds | index("rust-test") != null) and
    ($kinds | index("translation-pipeline") != null) and
    (($assumption_kinds | index("foreign-observational-conformance") == null) or
      ($kinds | index("lean-external-model") != null))) and
  (.contract.clauses | map(.id)) as $clause_ids |
  (.assumptions | map(.id)) as $assumption_ids |
  (.touchpoints | map(.id)) as $touchpoint_ids |
  (.evidence | type == "array" and length > 0 and unique_by_field("id")) and
  (all(.evidence[];
    valid_evidence($clause_ids; $assumption_ids; $touchpoint_ids))) and
  (.evidence | map(.id)) as $evidence_ids |
  (.evidence_policy.required | type == "array" and length > 0) and
  (all(.evidence_policy.required[];
    . as $id | $evidence_ids | index($id) != null)) and
  (.defeaters | type == "array" and length > 0 and unique_by_field("id")) and
  (all(.defeaters[];
    (.id | nonempty_string) and (.when | nonempty_string) and
    (.action | member_of(["stale", "contradicted", "withdraw"])))) and
  (.status.logical_status == "assumed") and
  (.status.corroboration_status |
    member_of(["current", "untested", "stale", "contradicted"])) and
  (.status.corroboration_status ==
    ($claim | derived_status(.evidence_policy.required))) and
  (.review_history | type == "array" and length > 0) and
  (.review_history | map(.date) == (map(.date) | sort)) and
  # The R-169 sequence law, claim half: strictly increasing within the
  # claim. The global bijection onto 0..rows is a ledger law below.
  (.review_history | map(.review_seq) as $sequences |
    ($sequences == ($sequences | sort)) and
    ($sequences == ($sequences | unique))) and
  (all(.review_history[];
    (.date | type == "string" and test("^[0-9]{4}-[0-9]{2}-[0-9]{2}$")) and
    (.decision | member_of(["established", "renewed", "withdrawn"])) and
    (.review_seq | type == "number" and . >= 0 and floor == .) and
    (.touchpoint_set_sha256 | type == "string" and test("^[0-9a-f]{64}$")) and
    (.evidence_reviewed | type == "array" and length > 0) and
    (all(.evidence_reviewed[]; . as $id | $evidence_ids | index($id) != null)) and
    (.rationale | nonempty_string)));

# The history_law marker is the append-only epoch: the chain walk in
# verify.sh and the sentry applies the prefix law from the first
# committed version carrying a marker, and the law may not be repealed
# or downgraded. Pre-law history is recorded as it was, never judged
# retroactively. append-only-v2 (R-169) mints review_seq; its single
# adoption boundary compares rows modulo the minted field.
#
# The history_commitment is the RFC 9162 head over the review rows in
# review_seq order, each row canonicalized per RFC 8785 joined with its
# claim id. This validator holds the shape, the sequence bijection, and
# the printable-ASCII domain (inside which jq's @json and RFC 8785
# agree, making the two-language digest parity a checked invariant);
# head recomputation and the checkpoint's consistency proof are the
# sentry's, in tests/marcellus.rs.
closed(["claims", "history_commitment", "history_law", "schema"]) and
(.schema == 3) and
(.history_law == "append-only-v2") and
(.history_commitment |
  closed(["canonicalization", "root_hash", "tree_size"]) and
  (.canonicalization == "rfc8785-claim-row-v1") and
  (.root_hash | type == "string" and test("^[0-9a-f]{64}$")) and
  (.tree_size | type == "number" and floor == .)) and
([.claims[].review_history[]] | length) as $rows |
(.history_commitment.tree_size == $rows) and
(($rows != 0) or
 (.history_commitment.root_hash == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")) and
([.claims[].review_history[].review_seq] | sort == [range(0; $rows)]) and
(all(.. | strings; test("[^ -~]") | not)) and
(.claims | type == "array" and unique_by_field("id")) and
(all(.claims[]; valid_claim))
