# ShantiDraconis Universal Build — bootstrap
Run from this directory: lake build ShantiDraconis; lake build shantidraconis; lake exe shantidraconis discover; lake exe shantidraconis index.
Requires Python 3 and authenticated gh CLI with access to all owned repositories. Discovery paginates repositories and branches and records head SHAs. Indexing preserves the existing recovery index and hashes local sources.
This is a fail-closed bootstrap, not a complete ecosystem build. Remote source recovery, historical commit traversal, toolchain partitioning, agent execution and kernel axiom auditing remain unimplemented. Audit/certify/universal exit nonzero until these are implemented. No mathematical certification is asserted.
