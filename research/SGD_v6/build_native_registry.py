from pathlib import Path
import json,hashlib,re
r=Path(__file__).resolve().parent.parent; s=r/'sgd_motor/SGD'; base=r/'core/atk-kernel'
f=base/'ATK/Oraculo/FolhasLEGI20261230.lean'; block=base/'ATK/Oraculo/LEGIMathBlocks20261231.lean'; u=base/'ATK/Oraculo/LEGIUnconditionalInputs20261231.lean'
def b(p):
 v=p.read_bytes();return hashlib.sha1(b'blob '+str(len(v)).encode()+b'\0'+v).hexdigest()
fs=f.read_text();seg=fs.split('structure FolhasLEGI ',1)[1].split('/--',1)[0]
fields=re.findall(r'^  ([A-Za-z0-9]+) : (.+)$',seg,re.M);assert len(fields)==11
info={
 'rh':('W01','Riemann','rh_exact','CompressionUnbounded concrete: prove cumulative capture diverges; Burnol floor is lower bound, not RH'),
 'beal':('W02','Beal','beal_exact','exclude all remaining primitive tuples satisfying exact full precision, not just two strict subclasses'),
 'nsO3':('W03','NavierStokes','ns_exact','universal control of adaptive angular restart residual for original PDE'),
 'pnp':('W04','PNP','pnp_exact','SATLengthRecordDivergence / original universal separation; historical G21 #649 retained open'),
 'bsdB6':('W05','BSD','BSD.ponteB6','Gross–Zagier–Kolyvagin low-rank transport in faithful model'),
 'bsdO6':('W06','BSD','BSD.produtorO6','high-rank equality of analytic and algebraic ranks'),
 'bsdO7':('W07','BSD','bsdO7_exact','exact refined coefficient identity and uniform Sha bound; each individual layer finite does not imply global finitude'),
 'hodgeB5':('W08','Hodge','Hodge.ponteB5','glue genuine affine evaluation topology and faithful Lefschetz/cycle map'),
 'hodgeO5':('W09','Hodge','Hodge.produtorO5','universal rational Hodge class algebraic representation'),
 'ymB7':('W10','YangMills','YM.ponteB7','faithful OS reconstruction for constructed continuous theory'),
 'ymO8':('W11','YangMills','YM.produtorO8','nontrivial continuous theory and positive mass gap')}
pin='f90b768422f11050a20d267a33c68bb06bffae8e';rows=[]
for name,typ in fields:
 ident,fam,transport,residual=info[name]
 row={'id':ident,'family':fam,'field':name,'actual_native_type':typ,'source_pin':pin,'source_blob':b(f),'source_path':'atk-kernel/ATK/Oraculo/FolhasLEGI20261230.lean','transport':transport,'terminal_consumer':'ATK.Oraculo.LEGI.original_terminal_terms_of_LEGI','residual_obstruction':residual,'proof':{'status':'UNCONDITIONAL_TERM_NOT_PRODUCED'},'terminal_discharge':False,'metadata':'HodgeModel and YMModel remain explicit where required'}
 rows.append(row)
 d=s/'TerminalWitnesses'/f'{ident}_{fam}_{name}';d.mkdir(exist_ok=True);(d/'Witness.json').write_text(json.dumps(row,ensure_ascii=False,indent=2)+'\n')
(s/'TerminalWitnesses/Registry.json').write_text(json.dumps({'scope':'actual exact native leaves; no asserted inhabitance','pin':pin,'witnesses':rows,'proved':0,'total':11},indent=2)+'\n')
u_seg=u.read_text().split('structure UnconditionalInputs : Prop where',1)[1].split('/--',1)[0]
u_fields=re.findall(r'^  ([A-Za-z0-9]+) :',u_seg,re.M);assert len(u_fields)==15
terms=u.read_text().split('theorem unconditionalInputs : UnconditionalInputs where',1)[1].split('/--',1)[0]
terms_dict={m[1]:m[2] for m in re.finditer(r'^  ([A-Za-z0-9]+) := (.+)$',terms,re.M)};assert len(terms_dict)==15
(s/'NativeEvidence/Provenance.json').write_text(json.dumps({'pin':pin,'source_blobs':{str(p.relative_to(base)):b(p) for p in [f,block,u]},'unconditional_inputs_term':'ATK.Oraculo.LEGI.unconditionalInputs','verified_fields':terms_dict,'auxiliary_inputs':15,'terminal_witnesses':0,'final_root':0,'note':'These fields do not manufacture terminal proof terms.'},indent=2)+'\n')
orig=json.loads((s/'Parameters/Exact186_original.json').read_text());assert len(orig['slots'])==186
updates={
('beal',19):('ALL_POWERED_BASE_DIVISORS','ATK.BealCoprimeExponentPrecision.precision_restriction_of_solution','For every positive powered-base divisor M, the indicated two unit residues have a common root with exchanged exponents when the exponents are coprime; four orientations with signs. Guard: positive x,y,z, a.Coprime b, actual equality. No universal scalar is assigned.'),
('beal',22):('PAIRWISE_COPRIME_UNDER_SOLUTION','ATK.BealReduction.coprime_ac_de_ab; ATK.BealReduction.coprime_bc_de_ab','From coprime a,b and positive exponents satisfying the equation, derive coprime a,c and b,c.'),
('bsd',16):('EXACT_FINITE_LAYER_FORMULA_NOT_GLOBAL_CARDINAL','ATK.BSDEllipticSelmerUnconditional.sha_layer_cardinality; ATK.LEGIShaExactPrimeSpectrum.sha_exact_prime_rank_product','For E/ℚ elliptic and n>0, |Sha[n]|=|Sel_n|/(n^rank·|E(ℚ)[n]|), exact finite product of primary ranks. |Sha| globally remains unknown.'),
('bsd',18):('EXACT_TORSION_LAYER_FINITE','ATK.BSDEllipticSelmerCardinalityFormula.rational_torsion_layer_finite','For elliptic E and n>0, E(ℚ)[n] finite. No curve-specific cardinal value without curve input.'),
('bsd',19):('EXACT_CONDITIONAL_VALUE_AND_PRODUCT','ATK.BSDTamagawaFiniteSupport.tamagawa_factor_eq_one_outside; tamagawa_eq_explicit_finite_prod','c_v=1 exactly outside tamagawaBadPlaces E; global factor equals finite product over that support. Other c_v depend on E and place.'),
('bsd',15):('FINITE_N_LAYERS_NOT_GLOBAL_FINITE','ATK.BSDEllipticSelmerUnconditional.finite_sha_layer; sha_uniform_B_residual','For every positive n, Sha[n] finite. Uniform B bound equivalent to global finitude, still open.'),
('hodge',13):('EXACT_LINEAR_CYCLE_RECONSTRUCTION_WITH_SUPPLIED_CYCLES','SGD.SpecializedHBP.hodge_reconstruction_native','A supplied rational linear combination of original cycle classes gives an algebraic target, subject to Coerente and exact cycle witnesses. Existence universally still open.'),
('hodge',22):('CANONICAL_AFFINE_EVALUATION_TOPOLOGY','ATK.HodgeAffineEvaluationTopology20261231.schemeBasicOpenHomeomorph','Actual section-ring localization corresponds homeomorphically to the basic open. This does not determine a global cohomological defect norm.'),
('riemann',23):('EXACT_L2_REMAINDER_LIMIT_K0','ATK.BurnolZetaPhase.zeta_phase_remainder_limit','Pole-subtracted remainder for concrete gamma-ratio zeta phase converges in L² at any height; no raw numeric tail assigned.'),
('riemann',24):('EXACT_L2_REMAINDER_LIMIT_K0','ATK.BurnolZetaPhase.zeta_phase_remainder_limit','Same complex L² remainder preserves both real and imaginary components; no independent imaginary scalar assigned.'),
('yangMills',27):('FINITE_SPECTRAL_CONDITIONAL_POLYNOMIAL_SIGN','SGDRYNFinite.finite_qk_nonneg; finite_qk_negative_has_below','For finite nonnegative spectral weights, support ≥m implies every Q_k≥0; a negative test gives atom below m. Continuous model and positive gap not produced.')
}
for x in orig['slots']:
 k=(x['native_id']['family'],x['native_id']['slot'])
 x['resolution']={'state':x['status'],'global_scalar_assignment':'NOT_JUSTIFIED_BY_NATIVE_RELATIONS'}
 if k in updates:
  typ,proof,condition=updates[k]
  x['additional_verified_native_relation']={'status':typ,'proof_reference':proof,'exact_statement_with_guards':condition,'correspondence_scope':'native relation for matching mathematical object; anonymous scalar correspondence not assumed','terminal_discharge':False}
orig['source_git_blob']='737d9ba2eb69104e0691c6986980e93a98acb4f7'
orig['updated_pin']=pin;orig['additional_relation_entries']=len(updates);orig['terminal_scalar_values_invented']=0;orig['global_terminal_discharge']=0
(s/'Parameters/Exact186.json').write_text(json.dumps(orig,ensure_ascii=False,indent=2)+'\n')
print('11 exact leaves;15 proven auxiliary inputs;186 parameter records;added native relation entries',len(updates))
