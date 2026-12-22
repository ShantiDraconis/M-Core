# Certificado ATK v1 — ShantiDraconis/m-core-bsd

- Commit verificado: `83eb7e46b98fe8a5ac760c0ded60ff088ce2356a` (tag `atk-kernel-cert-v1`)
- Gerado em: 2026-10-11T23:51:53+00:00
- Teoremas aceitos pelo kernel: **5/5**

## ATK kernel check
- Execução: https://github.com/ShantiDraconis/m-core-bsd/actions/runs/38185385951
- Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
- SHA-256 das fontes: `c7510c0bdf12d1215e67539097ed8a7e2596b218004864aa8dc1500af85b08b3`
- Job “Lean 4 + Mathlib — compilação e auditoria de axiomas”: success
- Job “BSD — termos da fórmula para curvas concretas (PARI/GP)”: success

| Teorema | Veredito | Axiomas |
|---|---|---|
| `ATK.BSD.regulator_det_identity` | ✅ CERTIFIED  | propext, Classical.choice, Quot.sound |
| `ATK.BSD.regulator_two_pos` | ✅ CERTIFIED  | propext, Classical.choice, Quot.sound |
| `ATK.BSD.sha_recovery` | ✅ CERTIFIED  | propext, Classical.choice, Quot.sound |
| `ATK.BSD.torsion_contains_zero` | ✅ CERTIFIED  | propext, Classical.choice, Quot.sound |
| `ATK.BSD.torsion_card_pos` | ✅ CERTIFIED  | propext, Classical.choice, Quot.sound |

## Resultados numéricos registrados
- **BSD 234446a1**: N=234446 a=[1, -1, 0, -79, 289]; r_an=4 r_alg∈[4,4]; L^(r)(1)/r!=8.94384739590089; Omega=2.97267184726334; Reg=1.50434488827528; tors=1 prod_c_p=2; Sha_an=1.00000000000; geradores=cremona; posto_igual=True Sha_quadrado_inteiro=True
- **BSD 1058d1**: N=1058 a=[1, -1, 0, -332311, -73733731]; r_an=0 r_alg∈[0,0]; L^(r)(1)/r!=2.48536002785204; Omega=0.0994144011140814; Reg=1.00000000000000; tors=1 prod_c_p=1; Sha_an=25.0000000000; geradores=ellrank; posto_igual=True Sha_quadrado_inteiro=True
- **BSD 960d1**: N=960 a=[0, -1, 0, -900, -10098]; r_an=0 r_alg∈[0,0]; L^(r)(1)/r!=1.74312580399226; Omega=0.871562901996130; Reg=1.00000000000000; tors=2 prod_c_p=2; Sha_an=4.00000000000; geradores=ellrank; posto_igual=True Sha_quadrado_inteiro=True
- **BSD 681b1**: N=681 a=[1, 1, 0, -1154, -15345]; r_an=0 r_alg∈[0,0]; L^(r)(1)/r!=1.84481520612682; Omega=0.819917869389698; Reg=1.00000000000000; tors=4 prod_c_p=4; Sha_an=9.00000000000; geradores=ellrank; posto_igual=True Sha_quadrado_inteiro=True
- **BSD 571a1**: N=571 a=[0, -1, 1, -929, -10595]; r_an=0 r_alg∈[0,0]; L^(r)(1)/r!=1.72936502508744; Omega=0.432341256271861; Reg=1.00000000000000; tors=1 prod_c_p=1; Sha_an=4.00000000000; geradores=ellrank; posto_igual=True Sha_quadrado_inteiro=True
- **BSD 5077a1**: N=5077 a=[0, 0, 1, -7, 6]; r_an=3 r_alg∈[3,3]; L^(r)(1)/r!=1.73184990011930; Omega=4.15168798308693; Reg=0.417143558758384; tors=1 prod_c_p=1; Sha_an=1.00000000000; geradores=cremona; posto_igual=True Sha_quadrado_inteiro=True
- **BSD 389a1**: N=389 a=[0, 1, 1, -2, 0]; r_an=2 r_alg∈[2,2]; L^(r)(1)/r!=0.759316500288427; Omega=4.98042512171011; Reg=0.152460177943144; tors=1 prod_c_p=1; Sha_an=1.00000000000; geradores=cremona; posto_igual=True Sha_quadrado_inteiro=True
- **BSD 37a1**: N=37 a=[0, 0, 1, -1, 0]; r_an=1 r_alg∈[1,1]; L^(r)(1)/r!=0.305999773834052; Omega=5.98691729246392; Reg=0.0511114082399688; tors=1 prod_c_p=1; Sha_an=1.00000000000; geradores=cremona; posto_igual=True Sha_quadrado_inteiro=True
- **BSD 14a1**: N=14 a=[1, 0, 1, 4, -6]; r_an=0 r_alg∈[0,0]; L^(r)(1)/r!=0.330223659344481; Omega=1.98134195606688; Reg=1.00000000000000; tors=6 prod_c_p=6; Sha_an=1.00000000000; geradores=ellrank; posto_igual=True Sha_quadrado_inteiro=True
- **BSD 11a1**: N=11 a=[0, -1, 1, -10, -20]; r_an=0 r_alg∈[0,0]; L^(r)(1)/r!=0.253841860855911; Omega=1.26920930427955; Reg=1.00000000000000; tors=5 prod_c_p=5; Sha_an=1.00000000000; geradores=ellrank; posto_igual=True Sha_quadrado_inteiro=True

Lemas auxiliares e cálculos concretos. Nenhuma das sete conjecturas foi provada; OPEN_MATH=true.
