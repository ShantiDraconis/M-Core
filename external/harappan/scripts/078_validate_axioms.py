import re, sys
from pathlib import Path
expected = set(["Harappan.merge_total","Harappan.transcribed_total","Harappan.printed_total","Harappan.equal_totals","Harappan.different_profiles","Harappan.corpus_size","Harappan.corpus_total","Harappan.corpus_ids","Harappan.graphic_size","Harappan.graphic_ids","Harappan.excluded_count","Harappan.empty_count","Harappan.component_count","Harappan.reflection_count","Harappan.inversion_count","Harappan.duplication_count","Harappan.fusion_count","Harappan.repetition_tokens","Harappan.bound_duplicate_tokens","Harappan.count_refl","Harappan.count_symm","Harappan.count_trans","Harappan.add_assoc_count","Harappan.fuse_comm_count","Harappan.reflect_count_equiv","Harappan.duplicate_count_equiv","Harappan.isa_size","Harappan.isa_ids","Harappan.size_val_unit","Harappan.size_exec_op","Harappan.size_reg_state","Harappan.size_grid_mem","Harappan.size_flow_vec","Harappan.size_loop_iter","Harappan.size_bit_mod","Harappan.size_link_if","Harappan.size_term_eof","Harappan.empty_boundary","Harappan.nonempty_boundary","Harappan.singleton_terminal","Harappan.modifier_count","Harappan.isolated_vertex_rank","Harappan.readings_size","Harappan.readings_ids","Harappan.interpretation_length","Harappan.interpretation_append","Harappan.registry_alignment"])
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = {}
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line.strip())
    if m:
        name, axioms = m.groups()
        if name in seen:
            raise SystemExit("Duplicate audit: " + name)
        seen[name] = set(a.strip() for a in (axioms or "").split(",") if a.strip())
if set(seen) != expected:
    raise SystemExit(f"Missing: {expected-set(seen)}; unexpected: {set(seen)-expected}")
for name, axioms in seen.items():
    if axioms - allowed:
        raise SystemExit(f"Unauthorized axioms in {name}: {axioms-allowed}")
print(f"AXIOM_ALLOWLIST_PASS {len(seen)}/{len(expected)}")
