import ATK.D256Tail.QuadReplay
namespace ATK.D256Tail.Scaled
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem pairCheck_1_1 : pairFixed 1 1 = ⟨1260661401507729266043085703302,1260661401507890894171330234124⟩ := by decide +kernel
#print axioms pairCheck_1_1
theorem pairCheck_1_2 : pairFixed 1 2 = ⟨772209255990743110124737382388,772209255991001033539215792344⟩ := by decide +kernel
#print axioms pairCheck_1_2
theorem pairCheck_2_3 : pairFixed 2 3 = ⟨441103509279165274105425598891,441103509279638566635034918086⟩ := by decide +kernel
#print axioms pairCheck_2_3
theorem pairCheck_3_7 : pairFixed 3 7 = ⟨220755790010355311506951689194,220755790010974488203923195928⟩ := by decide +kernel
#print axioms pairCheck_3_7
theorem pairCheck_16_17 : pairFixed 16 17 = ⟨71690556858542089035299665315,71690556859343488072092899088⟩ := by decide +kernel
#print axioms pairCheck_16_17
theorem pairCheck_32_33 : pairFixed 32 33 = ⟨37259441178869221833074452280,37259441179706166944080246225⟩ := by decide +kernel
#print axioms pairCheck_32_33
end ATK.D256Tail.Scaled
