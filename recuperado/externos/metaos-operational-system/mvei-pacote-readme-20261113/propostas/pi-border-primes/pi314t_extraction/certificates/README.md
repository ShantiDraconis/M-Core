# Certificates

Generated certificates are immutable evidence: never edit a certificate to change a result. A rerun creates a new certificate whose provenance identifies the software commit and source manifest digest.

Object certificate minimum: schema, source key, source metadata, exact bytes observed, exact extracted digit count, SHA-256, counts 0..9, first/last extracted digit, transition summary, extraction implementation/version, UTC execution timestamps, status.

Global certificate minimum: ordered manifest SHA-256, set/list of object-certificate digests, software commit SHA, total digits, counts 0..9, exact percentages as rational numerator/denominator (decimal rendering optional), global invariants, independent-check status and final result SHA-256.

`GREEN` is gate-scoped. The final global certificate is forbidden until every required gate in `PROTOCOL.md` is GREEN.
