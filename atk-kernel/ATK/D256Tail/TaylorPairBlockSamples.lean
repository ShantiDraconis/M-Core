import ATK.D256Tail.SymmetricPairReplay
namespace ATK.D256Tail.Scaled
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem taylorPairCheck_1_1 : symTaylorPair 1 1 = ⟨1260661401507728866043085703302,1260661401507891294171330234124⟩ := by decide +kernel
#print axioms taylorPairCheck_1_1
theorem taylorPairCheck_3_7 : symTaylorPair 3 7 = ⟨220755790010353235318824988523,220755790010976564389145683957⟩ := by decide +kernel
#print axioms taylorPairCheck_3_7
theorem taylorPairCheck_16_17 : symTaylorPair 16 17 = ⟨71690556858539480212225104281,71690556859346096895836896338⟩ := by decide +kernel
#print axioms taylorPairCheck_16_17
theorem taylorPairCheck_127_128 : symTaylorPair 127 128 = ⟨9746351459694830438135805435,9746351460565745059521170890⟩ := by decide +kernel
#print axioms taylorPairCheck_127_128
theorem taylorPairCheck_255_256 : symTaylorPair 255 256 = ⟨4893623667614936339541737258,4893623668490847854348630219⟩ := by decide +kernel
#print axioms taylorPairCheck_255_256
theorem rowBlockCheck_0_0_8 : rowBlock symTaylorPair 0 0 8 = ⟨-408432668971508451480410316468,-408432668970013038702334303445⟩ := by decide +kernel
#print axioms rowBlockCheck_0_0_8
theorem rowBlockCheck_0_8_8 : rowBlock symTaylorPair 0 8 8 = ⟨91189669214535904358302677334,91189669215748106901968683856⟩ := by decide +kernel
#print axioms rowBlockCheck_0_8_8
theorem rowBlockCheck_1_0_8 : rowBlock symTaylorPair 1 0 8 = ⟨535897015667865171285697671362,535897015669612540657469257664⟩ := by decide +kernel
#print axioms rowBlockCheck_1_0_8
theorem rowBlockCheck_7_8_4 : rowBlock symTaylorPair 7 8 4 = ⟨44982638548743755676881010,44982638563431375693285792⟩ := by decide +kernel
#print axioms rowBlockCheck_7_8_4
end ATK.D256Tail.Scaled
