import ClayRiemannProof.CertifiedZeros.LargerBallSlice52

namespace ClayRiemannProof.CertifiedZeros.ConsumerReplay52
open LargerBall

def replay_B_nonneg := LargerBall.B_nonneg exact_hB
def replay_dq := dq_le_geral exact_hB exact_r1 exact_r2 exact_budget exact_dl
def replay_lip := lip_g_geral exact_hB exact_r1 exact_r2 exact_budget exact_dl exact_condition
def replay_maps := g_maps_geral exact_hB exact_r1 exact_r2 exact_budget exact_dl exact_condition exact_rr
def replay_terminal := zero_na_bola_optimized
#print axioms replay_B_nonneg
#print axioms replay_dq
#print axioms replay_lip
#print axioms replay_maps
#print axioms replay_terminal
#check replay_dq
#check replay_lip
#check replay_maps
#check replay_terminal
end ClayRiemannProof.CertifiedZeros.ConsumerReplay52
