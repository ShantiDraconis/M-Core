# FINAL_ROOT lookup protocol

Start with docs/FINAL_ROOT_RECOVERY_INDEX.json. Resolve repository inventory and batch paths relative to docs/. Each branch entry is keyed by (repository, branch); resolve to commit SHA before fetching sources. Resume each non-null cursor and deduplicate branch names. Never treat a cursor or first page as complete.

## Evidence records
Each recovered source must carry repository, commit_sha, path, blob_sha, language, declaration, statement, dependencies, scope, evidence_status, build_run, axioms. Deduplicate source content by blob SHA while preserving every origin. Index declarations by qualified name and normalized statement, not filename alone. Preserve original source and distinguish excerpts from full files.

## Classification
DISCOVERED: search hit only. RECOVERED: full source fetched. CONDITIONAL: explicit unresolved mathematical premises. LOCAL_VERIFIED: exact local theorem verified with recorded build. TERMINAL_VERIFIED: exact intended global statement, faithful model, dependency and axiom audit, successful build. UNKNOWN: missing evidence. Never promote an alias, numerical experiment, or conditional implication to a terminal proof.

## Retrieval order
1. Search existing candidate index and historical source bundle.
2. Resolve matching declaration and all historical origins via branch batches.
3. Fetch pinned full sources and recursively resolve imports.
4. Compare statements and hypotheses across all repositories; reuse proven lemmas, flag circular dependencies.
5. Compile the assembled chain and record exact build and axioms before certification.

This protocol is a specification, not an implemented semantic search engine or a proof certificate.
