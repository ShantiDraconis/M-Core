#!/usr/bin/env python3
"""Emit finite proof certificate for a verified Horn snapshot with disjoint
necessary blocks. This is graph logic, not an embedding of source strings
as Lean propositions. Validate the full graph, then take an exact backward
slice after saturating the supplied facts."""
import hashlib,json,sys
from pathlib import Path
from minimo_gerador_horn import closed_set, proof_trace, verify_model

def canonical(obj):
    return json.dumps(obj,sort_keys=True,ensure_ascii=False,separators=(',',':')).encode()

def sha(obj):return hashlib.sha256(canonical(obj)).hexdigest()

def finset(xs):return '{'+', '.join(map(str,sorted(xs)))+'}' if xs else '∅'

def main():
    inp,cert,out,manifest=map(Path,sys.argv[1:5])
    x=json.loads(inp.read_text());c=json.loads(cert.read_text())
    assert hashlib.sha256(inp.read_bytes()).hexdigest()==c['input_sha256']
    rules=x['rules'];facts=x['facts']
    allowed=set(c['atom_labels']);targets=set(c.get('target_atoms',allowed))
    by={label:atom for atom,ls in c['atom_labels'].items() for label in ls}
    # Explicit blocks of exchangeable obligations in this snapshot only.
    blocks=[set(a) for a in c['separating_blocks']] if 'separating_blocks' in c else [{a} for a in c['mandatory']]+[
        {by['Beal'],by['O2']},
        {by['PNP'],by['O4']},
        {by['BSD'],by['B6'],by['O6']},
    ]
    assert len(blocks)==c['minimum']
    assert all(not a&b for i,a in enumerate(blocks) for b in blocks[i+1:])
    winner=next(set(s) for s in c['minimum_sets'] if {by['Beal'],by['PNP'],by['BSD']}<=set(s))
    base=set(closed_set(facts,rules))
    # Eliminate only facts already in the least positive closure.
    pending=[{'premises':sorted(set(r['premises'])-base),'conclusion':r['conclusion'],
              'reference':r['reference'],'original_rule_index':i}
             for i,r in enumerate(rules) if r['conclusion'] not in base]
    need=(targets|allowed)-base
    while True:
        old=set(need)
        for r in pending:
            if r['conclusion'] in need:need.update(r['premises'])
        if old==need:break
    slice_rules=[r for r in pending if r['conclusion'] in need]
    assert targets&base==set()
    # All backwards dependencies of a retained conclusion are retained.
    assert all(set(r['premises'])<=need for r in slice_rules)
    atoms=sorted(need);idx={a:i for i,a in enumerate(atoms)}
    full=closed_set(facts,rules,winner);tiny=closed_set({},slice_rules,winner)
    assert targets<=full.keys() and targets<=tiny.keys()
    trace=proof_trace(targets,tiny,slice_rules)
    trace_indices=[t['index'] for t in trace if t['kind']=='rule']
    valuations=[]
    for block in blocks:
        seeds=allowed-block
        v=set(closed_set({},slice_rules,seeds))
        vf=set(closed_set(facts,rules,seeds))
        missing=sorted(targets-v)
        assert missing and set(missing)==targets-vf
        assert verify_model({},slice_rules,seeds,v)
        assert verify_model(facts,rules,seeds,vf)
        valuations.append({'block':sorted(block),'missing':missing[0],
                           'mask':sum(1<<idx[a] for a in v),
                           'full_model_sha256':sha(sorted(vf)),
                           'slice_model_sha256':sha(sorted(v))})
    bsz=len(blocks)
    def rule(r):
        return '('+finset([idx[a] for a in r['premises']])+', '+str(idx[r['conclusion']])+')'
    def match(data):
        return '\n'.join(f'  | {i} => {a}' for i,a in enumerate(data[:-1]))+f'\n  | _ => {data[-1]}'
    ns=out.stem
    assert ns.isidentifier()
    lines=[
       'import ATK.Oraculo.HornMinimality',
       '',
       '/-! Finite snapshot: raw source extraction plus the ten separately',
       'kernel-checked transports. Atoms are indices, not Lean propositions.',
       'The certificate is a cardinal bound for this finite Horn slice ONLY.',
       'It is not a mathematical independence theorem or terminal proof.',
       'Snapshot SHA-256: '+c['input_sha256']+' -/',
       f'namespace ATK.Oraculo.{ns}',
       'open ATK.Oraculo.HornMinimality',
       'set_option maxHeartbeats 0',
       'set_option maxRecDepth 100000',
       'def rules : List (Rule Nat) := [',
       ',\n'.join('  '+rule(r) for r in slice_rules),
       ']',
       'def allowed : Finset Nat := '+finset(idx[a] for a in allowed),
       'def targets : Finset Nat := '+finset(idx[a] for a in targets),
       'def seeds : Finset Nat := '+finset(idx[a] for a in winner),
       'def trace : List (Rule Nat) := [',
       ',\n'.join('  '+rule(slice_rules[i]) for i in trace_indices),
       ']',
       f'def blocks (i : Fin {bsz}) : Finset Nat := match i.val with',
       match([finset(idx[a] for a in b) for b in blocks]),
       f'def masks (i : Fin {bsz}) : Nat := match i.val with',
       match([str(v['mask']) for v in valuations]),
       f'def missing (i : Fin {bsz}) : Nat := match i.val with',
       match([str(idx[v['missing']]) for v in valuations]),
       f'theorem closed_checks : ∀ i : Fin {bsz}, closedBits rules (masks i) = true := by decide',
       f'theorem outside_checks : ∀ i : Fin {bsz}, outsideBits allowed (blocks i) (masks i) = true := by decide',
       f'theorem missing_mem : ∀ i : Fin {bsz}, missing i ∈ targets := by decide',
       f'theorem missing_false : ∀ i : Fin {bsz}, (masks i).testBit (missing i) = false := by decide',
       f'theorem block_disjoint : ∀ i j : Fin {bsz}, i ≠ j → Disjoint (blocks i) (blocks j) := by decide',
       'theorem trace_check : ∀ r ∈ trace, r ∈ rules := by decide',
       'theorem target_check : targets ⊆ trace.foldl replayStep seeds := by decide',
       'theorem sufficient : Generates rules ∅ seeds targets := by',
       '  apply generates_of_replay trace_check',
       '  simpa using target_check',
       f'theorem minimum_cardinality : seeds.card = {bsz} ∧ Generates rules ∅ seeds targets ∧',
       f'    ∀ S : Finset Nat, S ⊆ allowed → Generates rules ∅ S targets → {bsz} ≤ S.card := by',
       '  refine ⟨by decide, sufficient, ?_⟩',
       '  intro S hS hG',
       '  have h := lower_bound_disjoint_blocks blocks block_disjoint hS hG (fun i => by',
       '    refine ⟨fun n => (masks i).testBit n = true, closedBits_sound (closed_checks i),',
       '      ?_, outsideBits_sound (outside_checks i), ?_⟩',
       '    · simp',
       '    · intro ht',
       '      have hbad := ht (missing i) (missing_mem i)',
       '      change (masks i).testBit (missing i) = true at hbad',
       '      rw [missing_false i] at hbad',
       '      contradiction)',
       '  simpa using h',
       '#print axioms closed_checks',
       '#print axioms outside_checks',
       '#print axioms block_disjoint',
       '#print axioms sufficient',
       '#print axioms minimum_cardinality',
       f'end ATK.Oraculo.{ns}',
    ]
    out.write_text('\n'.join(lines)+'\n')
    manifest.write_text(json.dumps({'input_sha256':c['input_sha256'],'scope':'Finite Horn logic; legacy text extraction not globally typechecked',
       'original_rules':len(rules),'base_facts':len(base),'slice_atoms':atoms,'slice_rules':slice_rules,
       'candidate_atoms':sorted(allowed),'target_atoms':sorted(targets),'winning_atoms':sorted(winner),'blocks':valuations,
       'trace_indices':trace_indices,'lean_source_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),
       'minimum':bsz,'full_graph_model_and_trace_checks':'PASS'},ensure_ascii=False,indent=2)+'\n')
    print('minimum',bsz,'slice atoms',len(atoms),'rules',len(slice_rules),'trace',len(trace_indices))

if __name__=='__main__':main()
