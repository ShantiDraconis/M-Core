import ATK.D256Tail.GridHalfCompute
import ATK.D256Tail.LiteralAEquality
import ATK.D256Tail.LiteralWCheck13
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Arow209_compute : Adata 209 = grid1FromRow wRow209 := Arow209_standalone
theorem Trow209_literal : totalFromRow wRow209 = 55924974937777546735867181032197979576156677110228006039769769627206379719403775073587353013347355948469024238948 := by decide +kernel
theorem Brow209_half : bRow209.take (209/2+1) = List.ofFn (fun i : Fin (209/2+1) => grid0FromRow wRow209 209 i.val) := by decide +kernel
theorem Brow209_reflect : ∀ a : Fin 209, 209/2<a.val → bRow209.getD a.val 0 + bRow209.getD (209-a.val) 0 = Adata 209 - (55924974937777546735867181032197979576156677110228006039769769627206379719403775073587353013347355948469024238948) := by decide +kernel
theorem Brow209_compute : bRow209 = List.ofFn (fun i : Fin 209 => grid0FromRow wRow209 209 i.val) := by
  apply browFromHalf 209 (by decide) bRow209 wRow209 wRow209_compute (by decide) Brow209_half
  rw [←Arow209_compute,Trow209_literal]
  exact Brow209_reflect
theorem Arow210_compute : Adata 210 = grid1FromRow wRow210 := Arow210_standalone
theorem Trow210_literal : totalFromRow wRow210 = 1619748119029078613741341444781426648692484795574053794937292693787549388484581915331327936281656383262049544422400 := by decide +kernel
theorem Brow210_half : bRow210.take (210/2+1) = List.ofFn (fun i : Fin (210/2+1) => grid0FromRow wRow210 210 i.val) := by decide +kernel
theorem Brow210_reflect : ∀ a : Fin 210, 210/2<a.val → bRow210.getD a.val 0 + bRow210.getD (210-a.val) 0 = Adata 210 - (1619748119029078613741341444781426648692484795574053794937292693787549388484581915331327936281656383262049544422400) := by decide +kernel
theorem Brow210_compute : bRow210 = List.ofFn (fun i : Fin 210 => grid0FromRow wRow210 210 i.val) := by
  apply browFromHalf 210 (by decide) bRow210 wRow210 wRow210_compute (by decide) Brow210_half
  rw [←Arow210_compute,Trow210_literal]
  exact Brow210_reflect
theorem Arow211_compute : Adata 211 = grid1FromRow wRow211 := Arow211_standalone
theorem Trow211_literal : totalFromRow wRow211 = 3055843043763899876839757696063415233235491974471297247936031140835390269269421316865991239770833917170364800912 := by decide +kernel
theorem Brow211_half : bRow211.take (211/2+1) = List.ofFn (fun i : Fin (211/2+1) => grid0FromRow wRow211 211 i.val) := by decide +kernel
theorem Brow211_reflect : ∀ a : Fin 211, 211/2<a.val → bRow211.getD a.val 0 + bRow211.getD (211-a.val) 0 = Adata 211 - (3055843043763899876839757696063415233235491974471297247936031140835390269269421316865991239770833917170364800912) := by decide +kernel
theorem Brow211_compute : bRow211 = List.ofFn (fun i : Fin 211 => grid0FromRow wRow211 211 i.val) := by
  apply browFromHalf 211 (by decide) bRow211 wRow211 wRow211_compute (by decide) Brow211_half
  rw [←Arow211_compute,Trow211_literal]
  exact Brow211_reflect
theorem Arow212_compute : Adata 212 = grid1FromRow wRow212 := Arow212_standalone
theorem Trow212_literal : totalFromRow wRow212 = 24297430991146845265857564507555832781066260985271345418087710757562266497699090006673764449410599175938950739328 := by decide +kernel
theorem Brow212_half : bRow212.take (212/2+1) = List.ofFn (fun i : Fin (212/2+1) => grid0FromRow wRow212 212 i.val) := by decide +kernel
theorem Brow212_reflect : ∀ a : Fin 212, 212/2<a.val → bRow212.getD a.val 0 + bRow212.getD (212-a.val) 0 = Adata 212 - (24297430991146845265857564507555832781066260985271345418087710757562266497699090006673764449410599175938950739328) := by decide +kernel
theorem Brow212_compute : bRow212 = List.ofFn (fun i : Fin 212 => grid0FromRow wRow212 212 i.val) := by
  apply browFromHalf 212 (by decide) bRow212 wRow212 wRow212_compute (by decide) Brow212_half
  rw [←Arow212_compute,Trow212_literal]
  exact Brow212_reflect
theorem Arow213_compute : Adata 213 = grid1FromRow wRow213 := Arow213_standalone
theorem Trow213_literal : totalFromRow wRow213 = 183184752141291952772604786927874604945604425222226369108758039227465421185164226732994753266426232160469834327848 := by decide +kernel
theorem Brow213_half : bRow213.take (213/2+1) = List.ofFn (fun i : Fin (213/2+1) => grid0FromRow wRow213 213 i.val) := by decide +kernel
theorem Brow213_reflect : ∀ a : Fin 213, 213/2<a.val → bRow213.getD a.val 0 + bRow213.getD (213-a.val) 0 = Adata 213 - (183184752141291952772604786927874604945604425222226369108758039227465421185164226732994753266426232160469834327848) := by decide +kernel
theorem Brow213_compute : bRow213 = List.ofFn (fun i : Fin 213 => grid0FromRow wRow213 213 i.val) := by
  apply browFromHalf 213 (by decide) bRow213 wRow213 wRow213_compute (by decide) Brow213_half
  rw [←Arow213_compute,Trow213_literal]
  exact Brow213_reflect
theorem Arow214_compute : Adata 214 = grid1FromRow wRow214 := Arow214_standalone
theorem Trow214_literal : totalFromRow wRow214 = 175938964747268527465504992065724615371965381557966078967277401356649914963635928563872131556736889583805942525440 := by decide +kernel
theorem Brow214_half : bRow214.take (214/2+1) = List.ofFn (fun i : Fin (214/2+1) => grid0FromRow wRow214 214 i.val) := by decide +kernel
theorem Brow214_reflect : ∀ a : Fin 214, 214/2<a.val → bRow214.getD a.val 0 + bRow214.getD (214-a.val) 0 = Adata 214 - (175938964747268527465504992065724615371965381557966078967277401356649914963635928563872131556736889583805942525440) := by decide +kernel
theorem Brow214_compute : bRow214 = List.ofFn (fun i : Fin 214 => grid0FromRow wRow214 214 i.val) := by
  apply browFromHalf 214 (by decide) bRow214 wRow214 wRow214_compute (by decide) Brow214_half
  rw [←Arow214_compute,Trow214_literal]
  exact Brow214_reflect
theorem Arow215_compute : Adata 215 = grid1FromRow wRow215 := Arow215_standalone
theorem Trow215_literal : totalFromRow wRow215 = 38126581820952441020439622195203400195190949033824237421640173959113195959644043500375365752191784254392415747500 := by decide +kernel
theorem Brow215_half : bRow215.take (215/2+1) = List.ofFn (fun i : Fin (215/2+1) => grid0FromRow wRow215 215 i.val) := by decide +kernel
theorem Brow215_reflect : ∀ a : Fin 215, 215/2<a.val → bRow215.getD a.val 0 + bRow215.getD (215-a.val) 0 = Adata 215 - (38126581820952441020439622195203400195190949033824237421640173959113195959644043500375365752191784254392415747500) := by decide +kernel
theorem Brow215_compute : bRow215 = List.ofFn (fun i : Fin 215 => grid0FromRow wRow215 215 i.val) := by
  apply browFromHalf 215 (by decide) bRow215 wRow215 wRow215_compute (by decide) Brow215_half
  rw [←Arow215_compute,Trow215_literal]
  exact Brow215_reflect
theorem Arow216_compute : Adata 216 = grid1FromRow wRow216 := Arow216_standalone
theorem Trow216_literal : totalFromRow wRow216 = -258456281790864400716599666772164238682967285853487304926914308718363217482521845019930458217406711943361197636800 := by decide +kernel
theorem Brow216_half : bRow216.take (216/2+1) = List.ofFn (fun i : Fin (216/2+1) => grid0FromRow wRow216 216 i.val) := by decide +kernel
theorem Brow216_reflect : ∀ a : Fin 216, 216/2<a.val → bRow216.getD a.val 0 + bRow216.getD (216-a.val) 0 = Adata 216 - (-258456281790864400716599666772164238682967285853487304926914308718363217482521845019930458217406711943361197636800) := by decide +kernel
theorem Brow216_compute : bRow216 = List.ofFn (fun i : Fin 216 => grid0FromRow wRow216 216 i.val) := by
  apply browFromHalf 216 (by decide) bRow216 wRow216 wRow216_compute (by decide) Brow216_half
  rw [←Arow216_compute,Trow216_literal]
  exact Brow216_reflect
theorem Arow217_compute : Adata 217 = grid1FromRow wRow217 := Arow217_standalone
theorem Trow217_literal : totalFromRow wRow217 = 42582334863468937272224775163345187352053917771788521630578283917890371424254764644802758574540748787889546798944 := by decide +kernel
theorem Brow217_half : bRow217.take (217/2+1) = List.ofFn (fun i : Fin (217/2+1) => grid0FromRow wRow217 217 i.val) := by decide +kernel
theorem Brow217_reflect : ∀ a : Fin 217, 217/2<a.val → bRow217.getD a.val 0 + bRow217.getD (217-a.val) 0 = Adata 217 - (42582334863468937272224775163345187352053917771788521630578283917890371424254764644802758574540748787889546798944) := by decide +kernel
theorem Brow217_compute : bRow217 = List.ofFn (fun i : Fin 217 => grid0FromRow wRow217 217 i.val) := by
  apply browFromHalf 217 (by decide) bRow217 wRow217 wRow217_compute (by decide) Brow217_half
  rw [←Arow217_compute,Trow217_literal]
  exact Brow217_reflect
theorem Arow218_compute : Adata 218 = grid1FromRow wRow218 := Arow218_standalone
theorem Trow218_literal : totalFromRow wRow218 = 351890554784628422247818833520344639309834592967648939141938381376940935527652958063195130092616165634757308845824 := by decide +kernel
theorem Brow218_half : bRow218.take (218/2+1) = List.ofFn (fun i : Fin (218/2+1) => grid0FromRow wRow218 218 i.val) := by decide +kernel
theorem Brow218_reflect : ∀ a : Fin 218, 218/2<a.val → bRow218.getD a.val 0 + bRow218.getD (218-a.val) 0 = Adata 218 - (351890554784628422247818833520344639309834592967648939141938381376940935527652958063195130092616165634757308845824) := by decide +kernel
theorem Brow218_compute : bRow218 = List.ofFn (fun i : Fin 218 => grid0FromRow wRow218 218 i.val) := by
  apply browFromHalf 218 (by decide) bRow218 wRow218 wRow218_compute (by decide) Brow218_half
  rw [←Arow218_compute,Trow218_literal]
  exact Brow218_reflect
theorem Arow219_compute : Adata 219 = grid1FromRow wRow219 := Arow219_standalone
theorem Trow219_literal : totalFromRow wRow219 = 182308773377108154415210537761396182852080722383569726372278840521211088912320520702134323485191265269278330511240 := by decide +kernel
theorem Brow219_half : bRow219.take (219/2+1) = List.ofFn (fun i : Fin (219/2+1) => grid0FromRow wRow219 219 i.val) := by decide +kernel
theorem Brow219_reflect : ∀ a : Fin 219, 219/2<a.val → bRow219.getD a.val 0 + bRow219.getD (219-a.val) 0 = Adata 219 - (182308773377108154415210537761396182852080722383569726372278840521211088912320520702134323485191265269278330511240) := by decide +kernel
theorem Brow219_compute : bRow219 = List.ofFn (fun i : Fin 219 => grid0FromRow wRow219 219 i.val) := by
  apply browFromHalf 219 (by decide) bRow219 wRow219 wRow219_compute (by decide) Brow219_half
  rw [←Arow219_compute,Trow219_literal]
  exact Brow219_reflect
theorem Arow220_compute : Adata 220 = grid1FromRow wRow220 := Arow220_standalone
theorem Trow220_literal : totalFromRow wRow220 = -365550099950351611625714521809565508629515123053204633670512601755342062969537897358505786358480556575729820518400 := by decide +kernel
theorem Brow220_half : bRow220.take (220/2+1) = List.ofFn (fun i : Fin (220/2+1) => grid0FromRow wRow220 220 i.val) := by decide +kernel
theorem Brow220_reflect : ∀ a : Fin 220, 220/2<a.val → bRow220.getD a.val 0 + bRow220.getD (220-a.val) 0 = Adata 220 - (-365550099950351611625714521809565508629515123053204633670512601755342062969537897358505786358480556575729820518400) := by decide +kernel
theorem Brow220_compute : bRow220 = List.ofFn (fun i : Fin 220 => grid0FromRow wRow220 220 i.val) := by
  apply browFromHalf 220 (by decide) bRow220 wRow220 wRow220_compute (by decide) Brow220_half
  rw [←Arow220_compute,Trow220_literal]
  exact Brow220_reflect
theorem Arow221_compute : Adata 221 = grid1FromRow wRow221 := Arow221_standalone
theorem Trow221_literal : totalFromRow wRow221 = 22684038089761943512562878632191332876580991626692834294503419115986702175249097513662621760969087658174729622716 := by decide +kernel
theorem Brow221_half : bRow221.take (221/2+1) = List.ofFn (fun i : Fin (221/2+1) => grid0FromRow wRow221 221 i.val) := by decide +kernel
theorem Brow221_reflect : ∀ a : Fin 221, 221/2<a.val → bRow221.getD a.val 0 + bRow221.getD (221-a.val) 0 = Adata 221 - (22684038089761943512562878632191332876580991626692834294503419115986702175249097513662621760969087658174729622716) := by decide +kernel
theorem Brow221_compute : bRow221 = List.ofFn (fun i : Fin 221 => grid0FromRow wRow221 221 i.val) := by
  apply browFromHalf 221 (by decide) bRow221 wRow221 wRow221_compute (by decide) Brow221_half
  rw [←Arow221_compute,Trow221_literal]
  exact Brow221_reflect
theorem Arow222_compute : Adata 222 = grid1FromRow wRow222 := Arow222_standalone
theorem Trow222_literal : totalFromRow wRow222 = -1182245158501561252006179585114098886143630728556714440788075658995205304453867930594346368341784188020587160308736 := by decide +kernel
theorem Brow222_half : bRow222.take (222/2+1) = List.ofFn (fun i : Fin (222/2+1) => grid0FromRow wRow222 222 i.val) := by decide +kernel
theorem Brow222_reflect : ∀ a : Fin 222, 222/2<a.val → bRow222.getD a.val 0 + bRow222.getD (222-a.val) 0 = Adata 222 - (-1182245158501561252006179585114098886143630728556714440788075658995205304453867930594346368341784188020587160308736) := by decide +kernel
theorem Brow222_compute : bRow222 = List.ofFn (fun i : Fin 222 => grid0FromRow wRow222 222 i.val) := by
  apply browFromHalf 222 (by decide) bRow222 wRow222 wRow222_compute (by decide) Brow222_half
  rw [←Arow222_compute,Trow222_literal]
  exact Brow222_reflect
theorem Arow223_compute : Adata 223 = grid1FromRow wRow223 := Arow223_standalone
theorem Trow223_literal : totalFromRow wRow223 = 1121118693167005708346608708496127168376348579508557257720884887642057557196606083447334035720053382259517914108 := by decide +kernel
theorem Brow223_half : bRow223.take (223/2+1) = List.ofFn (fun i : Fin (223/2+1) => grid0FromRow wRow223 223 i.val) := by decide +kernel
theorem Brow223_reflect : ∀ a : Fin 223, 223/2<a.val → bRow223.getD a.val 0 + bRow223.getD (223-a.val) 0 = Adata 223 - (1121118693167005708346608708496127168376348579508557257720884887642057557196606083447334035720053382259517914108) := by decide +kernel
theorem Brow223_compute : bRow223 = List.ofFn (fun i : Fin 223 => grid0FromRow wRow223 223 i.val) := by
  apply browFromHalf 223 (by decide) bRow223 wRow223 wRow223_compute (by decide) Brow223_half
  rw [←Arow223_compute,Trow223_literal]
  exact Brow223_reflect
theorem Arow224_compute : Adata 224 = grid1FromRow wRow224 := Arow224_standalone
theorem Trow224_literal : totalFromRow wRow224 = 23979018017163068932444752366540652683258570545539402245274152542165695499225871203373203808469469014710736156848 := by decide +kernel
theorem Brow224_half : bRow224.take (224/2+1) = List.ofFn (fun i : Fin (224/2+1) => grid0FromRow wRow224 224 i.val) := by decide +kernel
theorem Brow224_reflect : ∀ a : Fin 224, 224/2<a.val → bRow224.getD a.val 0 + bRow224.getD (224-a.val) 0 = Adata 224 - (23979018017163068932444752366540652683258570545539402245274152542165695499225871203373203808469469014710736156848) := by decide +kernel
theorem Brow224_compute : bRow224 = List.ofFn (fun i : Fin 224 => grid0FromRow wRow224 224 i.val) := by
  apply browFromHalf 224 (by decide) bRow224 wRow224 wRow224_compute (by decide) Brow224_half
  rw [←Arow224_compute,Trow224_literal]
  exact Brow224_reflect
#print axioms Arow209_compute
#print axioms Brow224_compute
end ATK.D256Tail.Scaled.LiteralRows
