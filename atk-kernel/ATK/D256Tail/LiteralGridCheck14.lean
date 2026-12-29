import ATK.D256Tail.GridHalfCompute
import ATK.D256Tail.LiteralAEquality
import ATK.D256Tail.LiteralWCheck14
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Arow225_compute : Adata 225 = grid1FromRow wRow225 := Arow225_standalone
theorem Trow225_literal : totalFromRow wRow225 = 69150495417586149705651827390474853916991980887934157349342627823463132141920701787916198961389677586044255381440 := by decide +kernel
theorem Brow225_half : bRow225.take (225/2+1) = List.ofFn (fun i : Fin (225/2+1) => grid0FromRow wRow225 225 i.val) := by decide +kernel
theorem Brow225_reflect : ∀ a : Fin 225, 225/2<a.val → bRow225.getD a.val 0 + bRow225.getD (225-a.val) 0 = Adata 225 - (69150495417586149705651827390474853916991980887934157349342627823463132141920701787916198961389677586044255381440) := by decide +kernel
theorem Brow225_compute : bRow225 = List.ofFn (fun i : Fin 225 => grid0FromRow wRow225 225 i.val) := by
  apply browFromHalf 225 (by decide) bRow225 wRow225 wRow225_compute (by decide) Brow225_half
  rw [←Arow225_compute,Trow225_literal]
  exact Brow225_reflect
theorem Arow226_compute : Adata 226 = grid1FromRow wRow226 := Arow226_standalone
theorem Trow226_literal : totalFromRow wRow226 = 491506072062580554638371265028551485297053578249327197867507868554263657462690388557420275326305677483205682932224 := by decide +kernel
theorem Brow226_half : bRow226.take (226/2+1) = List.ofFn (fun i : Fin (226/2+1) => grid0FromRow wRow226 226 i.val) := by decide +kernel
theorem Brow226_reflect : ∀ a : Fin 226, 226/2<a.val → bRow226.getD a.val 0 + bRow226.getD (226-a.val) 0 = Adata 226 - (491506072062580554638371265028551485297053578249327197867507868554263657462690388557420275326305677483205682932224) := by decide +kernel
theorem Brow226_compute : bRow226 = List.ofFn (fun i : Fin 226 => grid0FromRow wRow226 226 i.val) := by
  apply browFromHalf 226 (by decide) bRow226 wRow226 wRow226_compute (by decide) Brow226_half
  rw [←Arow226_compute,Trow226_literal]
  exact Brow226_reflect
theorem Arow227_compute : Adata 227 = grid1FromRow wRow227 := Arow227_standalone
theorem Trow227_literal : totalFromRow wRow227 = 2681767955311037067340129597474738950180621714633860463457535131284496340344718844796329034077874861336095956476 := by decide +kernel
theorem Brow227_half : bRow227.take (227/2+1) = List.ofFn (fun i : Fin (227/2+1) => grid0FromRow wRow227 227 i.val) := by decide +kernel
theorem Brow227_reflect : ∀ a : Fin 227, 227/2<a.val → bRow227.getD a.val 0 + bRow227.getD (227-a.val) 0 = Adata 227 - (2681767955311037067340129597474738950180621714633860463457535131284496340344718844796329034077874861336095956476) := by decide +kernel
theorem Brow227_compute : bRow227 = List.ofFn (fun i : Fin 227 => grid0FromRow wRow227 227 i.val) := by
  apply browFromHalf 227 (by decide) bRow227 wRow227 wRow227_compute (by decide) Brow227_half
  rw [←Arow227_compute,Trow227_literal]
  exact Brow227_reflect
theorem Arow228_compute : Adata 228 = grid1FromRow wRow228 := Arow228_standalone
theorem Trow228_literal : totalFromRow wRow228 = -202805182619212858444114452243930794524392758715677048211412567654245258332348781040493221440418884476730258264576 := by decide +kernel
theorem Brow228_half : bRow228.take (228/2+1) = List.ofFn (fun i : Fin (228/2+1) => grid0FromRow wRow228 228 i.val) := by decide +kernel
theorem Brow228_reflect : ∀ a : Fin 228, 228/2<a.val → bRow228.getD a.val 0 + bRow228.getD (228-a.val) 0 = Adata 228 - (-202805182619212858444114452243930794524392758715677048211412567654245258332348781040493221440418884476730258264576) := by decide +kernel
theorem Brow228_compute : bRow228 = List.ofFn (fun i : Fin 228 => grid0FromRow wRow228 228 i.val) := by
  apply browFromHalf 228 (by decide) bRow228 wRow228 wRow228_compute (by decide) Brow228_half
  rw [←Arow228_compute,Trow228_literal]
  exact Brow228_reflect
theorem Arow229_compute : Adata 229 = grid1FromRow wRow229 := Arow229_standalone
theorem Trow229_literal : totalFromRow wRow229 = 2651465444114923921111642689744644021824903043803659669204437604624220960625506715728408651988828204612744689436 := by decide +kernel
theorem Brow229_half : bRow229.take (229/2+1) = List.ofFn (fun i : Fin (229/2+1) => grid0FromRow wRow229 229 i.val) := by decide +kernel
theorem Brow229_reflect : ∀ a : Fin 229, 229/2<a.val → bRow229.getD a.val 0 + bRow229.getD (229-a.val) 0 = Adata 229 - (2651465444114923921111642689744644021824903043803659669204437604624220960625506715728408651988828204612744689436) := by decide +kernel
theorem Brow229_compute : bRow229 = List.ofFn (fun i : Fin 229 => grid0FromRow wRow229 229 i.val) := by
  apply browFromHalf 229 (by decide) bRow229 wRow229 wRow229_compute (by decide) Brow229_half
  rw [←Arow229_compute,Trow229_literal]
  exact Brow229_reflect
theorem Arow230_compute : Adata 230 = grid1FromRow wRow230 := Arow230_standalone
theorem Trow230_literal : totalFromRow wRow230 = -707763590322380492860222833520159442694562452320097475528549783494646356374858639076676577017847200384284198240000 := by decide +kernel
theorem Brow230_half : bRow230.take (230/2+1) = List.ofFn (fun i : Fin (230/2+1) => grid0FromRow wRow230 230 i.val) := by decide +kernel
theorem Brow230_reflect : ∀ a : Fin 230, 230/2<a.val → bRow230.getD a.val 0 + bRow230.getD (230-a.val) 0 = Adata 230 - (-707763590322380492860222833520159442694562452320097475528549783494646356374858639076676577017847200384284198240000) := by decide +kernel
theorem Brow230_compute : bRow230 = List.ofFn (fun i : Fin 230 => grid0FromRow wRow230 230 i.val) := by
  apply browFromHalf 230 (by decide) bRow230 wRow230 wRow230_compute (by decide) Brow230_half
  rw [←Arow230_compute,Trow230_literal]
  exact Brow230_reflect
theorem Arow231_compute : Adata 231 = grid1FromRow wRow231 := Arow231_standalone
theorem Trow231_literal : totalFromRow wRow231 = -313235694124179822765590752699781148616603951668145108911702437351166928399014640267599778443956206595807416241040 := by decide +kernel
theorem Brow231_half : bRow231.take (231/2+1) = List.ofFn (fun i : Fin (231/2+1) => grid0FromRow wRow231 231 i.val) := by decide +kernel
theorem Brow231_reflect : ∀ a : Fin 231, 231/2<a.val → bRow231.getD a.val 0 + bRow231.getD (231-a.val) 0 = Adata 231 - (-313235694124179822765590752699781148616603951668145108911702437351166928399014640267599778443956206595807416241040) := by decide +kernel
theorem Brow231_compute : bRow231 = List.ofFn (fun i : Fin 231 => grid0FromRow wRow231 231 i.val) := by
  apply browFromHalf 231 (by decide) bRow231 wRow231 wRow231_compute (by decide) Brow231_half
  rw [←Arow231_compute,Trow231_literal]
  exact Brow231_reflect
theorem Arow232_compute : Adata 232 = grid1FromRow wRow232 := Arow232_standalone
theorem Trow232_literal : totalFromRow wRow232 = 56832672481318139333022820680196417560020283651296438439839062252543818105142297027421362860659496796311709369024 := by decide +kernel
theorem Brow232_half : bRow232.take (232/2+1) = List.ofFn (fun i : Fin (232/2+1) => grid0FromRow wRow232 232 i.val) := by decide +kernel
theorem Brow232_reflect : ∀ a : Fin 232, 232/2<a.val → bRow232.getD a.val 0 + bRow232.getD (232-a.val) 0 = Adata 232 - (56832672481318139333022820680196417560020283651296438439839062252543818105142297027421362860659496796311709369024) := by decide +kernel
theorem Brow232_compute : bRow232 = List.ofFn (fun i : Fin 232 => grid0FromRow wRow232 232 i.val) := by
  apply browFromHalf 232 (by decide) bRow232 wRow232 wRow232_compute (by decide) Brow232_half
  rw [←Arow232_compute,Trow232_literal]
  exact Brow232_reflect
theorem Arow233_compute : Adata 233 = grid1FromRow wRow233 := Arow233_standalone
theorem Trow233_literal : totalFromRow wRow233 = 3100048216590840229695418627999912954490120886945109744727324842141545361804135374492470419594129581954273462020 := by decide +kernel
theorem Brow233_half : bRow233.take (233/2+1) = List.ofFn (fun i : Fin (233/2+1) => grid0FromRow wRow233 233 i.val) := by decide +kernel
theorem Brow233_reflect : ∀ a : Fin 233, 233/2<a.val → bRow233.getD a.val 0 + bRow233.getD (233-a.val) 0 = Adata 233 - (3100048216590840229695418627999912954490120886945109744727324842141545361804135374492470419594129581954273462020) := by decide +kernel
theorem Brow233_compute : bRow233 = List.ofFn (fun i : Fin 233 => grid0FromRow wRow233 233 i.val) := by
  apply browFromHalf 233 (by decide) bRow233 wRow233 wRow233_compute (by decide) Brow233_half
  rw [←Arow233_compute,Trow233_literal]
  exact Brow233_reflect
theorem Arow234_compute : Adata 234 = grid1FromRow wRow234 := Arow234_standalone
theorem Trow234_literal : totalFromRow wRow234 = -60010550555433906405747868941372623978194588214894989901223992102737549973934786676277756915078163977129795783040 := by decide +kernel
theorem Brow234_half : bRow234.take (234/2+1) = List.ofFn (fun i : Fin (234/2+1) => grid0FromRow wRow234 234 i.val) := by decide +kernel
theorem Brow234_reflect : ∀ a : Fin 234, 234/2<a.val → bRow234.getD a.val 0 + bRow234.getD (234-a.val) 0 = Adata 234 - (-60010550555433906405747868941372623978194588214894989901223992102737549973934786676277756915078163977129795783040) := by decide +kernel
theorem Brow234_compute : bRow234 = List.ofFn (fun i : Fin 234 => grid0FromRow wRow234 234 i.val) := by
  apply browFromHalf 234 (by decide) bRow234 wRow234 wRow234_compute (by decide) Brow234_half
  rw [←Arow234_compute,Trow234_literal]
  exact Brow234_reflect
theorem Arow235_compute : Adata 235 = grid1FromRow wRow235 := Arow235_standalone
theorem Trow235_literal : totalFromRow wRow235 = 99280931161374979796339951913214522661263137562079595041630173184985225922147189009133683615205717090802661390500 := by decide +kernel
theorem Brow235_half : bRow235.take (235/2+1) = List.ofFn (fun i : Fin (235/2+1) => grid0FromRow wRow235 235 i.val) := by decide +kernel
theorem Brow235_reflect : ∀ a : Fin 235, 235/2<a.val → bRow235.getD a.val 0 + bRow235.getD (235-a.val) 0 = Adata 235 - (99280931161374979796339951913214522661263137562079595041630173184985225922147189009133683615205717090802661390500) := by decide +kernel
theorem Brow235_compute : bRow235 = List.ofFn (fun i : Fin 235 => grid0FromRow wRow235 235 i.val) := by
  apply browFromHalf 235 (by decide) bRow235 wRow235 wRow235_compute (by decide) Brow235_half
  rw [←Arow235_compute,Trow235_literal]
  exact Brow235_reflect
theorem Arow236_compute : Adata 236 = grid1FromRow wRow236 := Arow236_standalone
theorem Trow236_literal : totalFromRow wRow236 = 204504512283605661312462719236729219882721418737031753964594976768278816313766166472738680872578829090773412412864 := by decide +kernel
theorem Brow236_half : bRow236.take (236/2+1) = List.ofFn (fun i : Fin (236/2+1) => grid0FromRow wRow236 236 i.val) := by decide +kernel
theorem Brow236_reflect : ∀ a : Fin 236, 236/2<a.val → bRow236.getD a.val 0 + bRow236.getD (236-a.val) 0 = Adata 236 - (204504512283605661312462719236729219882721418737031753964594976768278816313766166472738680872578829090773412412864) := by decide +kernel
theorem Brow236_compute : bRow236 = List.ofFn (fun i : Fin 236 => grid0FromRow wRow236 236 i.val) := by
  apply browFromHalf 236 (by decide) bRow236 wRow236 wRow236_compute (by decide) Brow236_half
  rw [←Arow236_compute,Trow236_literal]
  exact Brow236_reflect
theorem Arow237_compute : Adata 237 = grid1FromRow wRow237 := Arow237_standalone
theorem Trow237_literal : totalFromRow wRow237 = 162247934759949766836609740923228583137304145629701685601572684919821745519598789654722799503776574985580117601648 := by decide +kernel
theorem Brow237_half : bRow237.take (237/2+1) = List.ofFn (fun i : Fin (237/2+1) => grid0FromRow wRow237 237 i.val) := by decide +kernel
theorem Brow237_reflect : ∀ a : Fin 237, 237/2<a.val → bRow237.getD a.val 0 + bRow237.getD (237-a.val) 0 = Adata 237 - (162247934759949766836609740923228583137304145629701685601572684919821745519598789654722799503776574985580117601648) := by decide +kernel
theorem Brow237_compute : bRow237 = List.ofFn (fun i : Fin 237 => grid0FromRow wRow237 237 i.val) := by
  apply browFromHalf 237 (by decide) bRow237 wRow237 wRow237_compute (by decide) Brow237_half
  rw [←Arow237_compute,Trow237_literal]
  exact Brow237_reflect
theorem Arow238_compute : Adata 238 = grid1FromRow wRow238 := Arow238_standalone
theorem Trow238_literal : totalFromRow wRow238 = -610401831084167864798049943693025020237798971966511292983213467634051921518261475821146620508395772004367737511936 := by decide +kernel
theorem Brow238_half : bRow238.take (238/2+1) = List.ofFn (fun i : Fin (238/2+1) => grid0FromRow wRow238 238 i.val) := by decide +kernel
theorem Brow238_reflect : ∀ a : Fin 238, 238/2<a.val → bRow238.getD a.val 0 + bRow238.getD (238-a.val) 0 = Adata 238 - (-610401831084167864798049943693025020237798971966511292983213467634051921518261475821146620508395772004367737511936) := by decide +kernel
theorem Brow238_compute : bRow238 = List.ofFn (fun i : Fin 238 => grid0FromRow wRow238 238 i.val) := by
  apply browFromHalf 238 (by decide) bRow238 wRow238 wRow238_compute (by decide) Brow238_half
  rw [←Arow238_compute,Trow238_literal]
  exact Brow238_reflect
theorem Arow239_compute : Adata 239 = grid1FromRow wRow239 := Arow239_standalone
theorem Trow239_literal : totalFromRow wRow239 = 2874330651982877419517491371219613025539459187668440856118688059418958079931484633500229589081910602340543779652 := by decide +kernel
theorem Brow239_half : bRow239.take (239/2+1) = List.ofFn (fun i : Fin (239/2+1) => grid0FromRow wRow239 239 i.val) := by decide +kernel
theorem Brow239_reflect : ∀ a : Fin 239, 239/2<a.val → bRow239.getD a.val 0 + bRow239.getD (239-a.val) 0 = Adata 239 - (2874330651982877419517491371219613025539459187668440856118688059418958079931484633500229589081910602340543779652) := by decide +kernel
theorem Brow239_compute : bRow239 = List.ofFn (fun i : Fin 239 => grid0FromRow wRow239 239 i.val) := by
  apply browFromHalf 239 (by decide) bRow239 wRow239 wRow239_compute (by decide) Brow239_half
  rw [←Arow239_compute,Trow239_literal]
  exact Brow239_reflect
theorem Arow240_compute : Adata 240 = grid1FromRow wRow240 := Arow240_standalone
theorem Trow240_literal : totalFromRow wRow240 = 176977082639787584830941776934738762870894949563567681962937735533351724570755623147529793404965963505997727507200 := by decide +kernel
theorem Brow240_half : bRow240.take (240/2+1) = List.ofFn (fun i : Fin (240/2+1) => grid0FromRow wRow240 240 i.val) := by decide +kernel
theorem Brow240_reflect : ∀ a : Fin 240, 240/2<a.val → bRow240.getD a.val 0 + bRow240.getD (240-a.val) 0 = Adata 240 - (176977082639787584830941776934738762870894949563567681962937735533351724570755623147529793404965963505997727507200) := by decide +kernel
theorem Brow240_compute : bRow240 = List.ofFn (fun i : Fin 240 => grid0FromRow wRow240 240 i.val) := by
  apply browFromHalf 240 (by decide) bRow240 wRow240 wRow240_compute (by decide) Brow240_half
  rw [←Arow240_compute,Trow240_literal]
  exact Brow240_reflect
#print axioms Arow225_compute
#print axioms Brow240_compute
end ATK.D256Tail.Scaled.LiteralRows
