# Exact de Bruijn strip producers: Round 54

Lean 4.35 / Mathlib 56a0058. Two exact historical hypotheses at ClayRiemannProof.Parametro.de_bruijn_meio (source commit 2c7d71edc439ac1bfb4a4162fabfa9b6df32a8cd) receive unconditional terms. The code replays the exact declarations and body in a narrow slice; the unchanged original sources are preserved. The strip-zero lemma has an independent proof at its original type via ATK.BaseRiemannXi.

1. H0_exact: H(0,z)=ξ(1/2+iz/2)/8 in the historical standard normalization, from the previously certified heat-integral scale transport.
2. standard_strip_general: for any nonnegative Δ, if all zeros of H0 are within |Im z|≤Δ, every zero of Ht, t≥0, satisfies (Im z)^2≤max(Δ²−2t,0). The arbitrary Δ is material: the earlier N6 bound fixed 1/4 in the ATK scale. Generalize the polynomial contraction to any B≥0, carry the bound to all finite approximants because their roots are exactly signed centered actual ξ zeros, apply the two uniform-limit/Hurwitz steps, and transport between heat scales.
3. original_consumer: both hypotheses discharged, standard Λ≤1/2. Also the explicit general implications Λ≤2b² if all ξ zeros lie within b of the critical line, and Λ>2b² forces an actual exterior ξ zero beyond b.

No proof of Λ≤0, Rodgers–Tao, or RH. FINAL_ROOT 0/7. Only standard axioms, no sorryAx. No main merge or redeploy.
