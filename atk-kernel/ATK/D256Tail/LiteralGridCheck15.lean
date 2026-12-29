import ATK.D256Tail.GridHalfCompute
import ATK.D256Tail.LiteralAEquality
import ATK.D256Tail.LiteralWCheck15
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Arow241_compute : Adata 241 = grid1FromRow wRow241 := Arow241_standalone
theorem Trow241_literal : totalFromRow wRow241 = 2255934495577662877758706918836863508619455877511178440592375545945382702364706989524862495555141344209998544492 := by decide +kernel
theorem Brow241_half : bRow241.take (241/2+1) = List.ofFn (fun i : Fin (241/2+1) => grid0FromRow wRow241 241 i.val) := by decide +kernel
theorem Brow241_reflect : ∀ a : Fin 241, 241/2<a.val → bRow241.getD a.val 0 + bRow241.getD (241-a.val) 0 = Adata 241 - (2255934495577662877758706918836863508619455877511178440592375545945382702364706989524862495555141344209998544492) := by decide +kernel
theorem Brow241_compute : bRow241 = List.ofFn (fun i : Fin 241 => grid0FromRow wRow241 241 i.val) := by
  apply browFromHalf 241 (by decide) bRow241 wRow241 wRow241_compute (by decide) Brow241_half
  rw [←Arow241_compute,Trow241_literal]
  exact Brow241_reflect
theorem Arow242_compute : Adata 242 = grid1FromRow wRow242 := Arow242_standalone
theorem Trow242_literal : totalFromRow wRow242 = -67141352396585702274409354635983892127499588696759580415699465715332562463099183567394425903920303857030103149312 := by decide +kernel
theorem Brow242_half : bRow242.take (242/2+1) = List.ofFn (fun i : Fin (242/2+1) => grid0FromRow wRow242 242 i.val) := by decide +kernel
theorem Brow242_reflect : ∀ a : Fin 242, 242/2<a.val → bRow242.getD a.val 0 + bRow242.getD (242-a.val) 0 = Adata 242 - (-67141352396585702274409354635983892127499588696759580415699465715332562463099183567394425903920303857030103149312) := by decide +kernel
theorem Brow242_compute : bRow242 = List.ofFn (fun i : Fin 242 => grid0FromRow wRow242 242 i.val) := by
  apply browFromHalf 242 (by decide) bRow242 wRow242 wRow242_compute (by decide) Brow242_half
  rw [←Arow242_compute,Trow242_literal]
  exact Brow242_reflect
theorem Arow243_compute : Adata 243 = grid1FromRow wRow243 := Arow243_standalone
theorem Trow243_literal : totalFromRow wRow243 = 5634103475722157004468737781230779664921562064106666044152926394723869866963025754846212267682686293580552792528 := by decide +kernel
theorem Brow243_half : bRow243.take (243/2+1) = List.ofFn (fun i : Fin (243/2+1) => grid0FromRow wRow243 243 i.val) := by decide +kernel
theorem Brow243_reflect : ∀ a : Fin 243, 243/2<a.val → bRow243.getD a.val 0 + bRow243.getD (243-a.val) 0 = Adata 243 - (5634103475722157004468737781230779664921562064106666044152926394723869866963025754846212267682686293580552792528) := by decide +kernel
theorem Brow243_compute : bRow243 = List.ofFn (fun i : Fin 243 => grid0FromRow wRow243 243 i.val) := by
  apply browFromHalf 243 (by decide) bRow243 wRow243 wRow243_compute (by decide) Brow243_half
  rw [←Arow243_compute,Trow243_literal]
  exact Brow243_reflect
theorem Arow244_compute : Adata 244 = grid1FromRow wRow244 := Arow244_standalone
theorem Trow244_literal : totalFromRow wRow244 = 34368814534721623238075972532252192636746991004404829050886275161131338284441183725159923792717186295636446588928 := by decide +kernel
theorem Brow244_half : bRow244.take (244/2+1) = List.ofFn (fun i : Fin (244/2+1) => grid0FromRow wRow244 244 i.val) := by decide +kernel
theorem Brow244_reflect : ∀ a : Fin 244, 244/2<a.val → bRow244.getD a.val 0 + bRow244.getD (244-a.val) 0 = Adata 244 - (34368814534721623238075972532252192636746991004404829050886275161131338284441183725159923792717186295636446588928) := by decide +kernel
theorem Brow244_compute : bRow244 = List.ofFn (fun i : Fin 244 => grid0FromRow wRow244 244 i.val) := by
  apply browFromHalf 244 (by decide) bRow244 wRow244 wRow244_compute (by decide) Brow244_half
  rw [←Arow244_compute,Trow244_literal]
  exact Brow244_reflect
theorem Arow245_compute : Adata 245 = grid1FromRow wRow245 := Arow245_standalone
theorem Trow245_literal : totalFromRow wRow245 = 11675242961297024630233689379348214420673960554956764077638941474811993497216093146950113307001550727423151117200 := by decide +kernel
theorem Brow245_half : bRow245.take (245/2+1) = List.ofFn (fun i : Fin (245/2+1) => grid0FromRow wRow245 245 i.val) := by decide +kernel
theorem Brow245_reflect : ∀ a : Fin 245, 245/2<a.val → bRow245.getD a.val 0 + bRow245.getD (245-a.val) 0 = Adata 245 - (11675242961297024630233689379348214420673960554956764077638941474811993497216093146950113307001550727423151117200) := by decide +kernel
theorem Brow245_compute : bRow245 = List.ofFn (fun i : Fin 245 => grid0FromRow wRow245 245 i.val) := by
  apply browFromHalf 245 (by decide) bRow245 wRow245 wRow245_compute (by decide) Brow245_half
  rw [←Arow245_compute,Trow245_literal]
  exact Brow245_reflect
theorem Arow246_compute : Adata 246 = grid1FromRow wRow246 := Arow246_standalone
theorem Trow246_literal : totalFromRow wRow246 = -858414474223371790967143949276401327053932665808415611237986136776586967421680402330557496451702886279227377355776 := by decide +kernel
theorem Brow246_half : bRow246.take (246/2+1) = List.ofFn (fun i : Fin (246/2+1) => grid0FromRow wRow246 246 i.val) := by decide +kernel
theorem Brow246_reflect : ∀ a : Fin 246, 246/2<a.val → bRow246.getD a.val 0 + bRow246.getD (246-a.val) 0 = Adata 246 - (-858414474223371790967143949276401327053932665808415611237986136776586967421680402330557496451702886279227377355776) := by decide +kernel
theorem Brow246_compute : bRow246 = List.ofFn (fun i : Fin 246 => grid0FromRow wRow246 246 i.val) := by
  apply browFromHalf 246 (by decide) bRow246 wRow246 wRow246_compute (by decide) Brow246_half
  rw [←Arow246_compute,Trow246_literal]
  exact Brow246_reflect
theorem Arow247_compute : Adata 247 = grid1FromRow wRow247 := Arow247_standalone
theorem Trow247_literal : totalFromRow wRow247 = 26475749493742917990618177322010976229513661188569372528490629035548212075004723481720688951722938458880447135192 := by decide +kernel
theorem Brow247_half : bRow247.take (247/2+1) = List.ofFn (fun i : Fin (247/2+1) => grid0FromRow wRow247 247 i.val) := by decide +kernel
theorem Brow247_reflect : ∀ a : Fin 247, 247/2<a.val → bRow247.getD a.val 0 + bRow247.getD (247-a.val) 0 = Adata 247 - (26475749493742917990618177322010976229513661188569372528490629035548212075004723481720688951722938458880447135192) := by decide +kernel
theorem Brow247_compute : bRow247 = List.ofFn (fun i : Fin 247 => grid0FromRow wRow247 247 i.val) := by
  apply browFromHalf 247 (by decide) bRow247 wRow247 wRow247_compute (by decide) Brow247_half
  rw [←Arow247_compute,Trow247_literal]
  exact Brow247_reflect
theorem Arow248_compute : Adata 248 = grid1FromRow wRow248 := Arow248_standalone
theorem Trow248_literal : totalFromRow wRow248 = 77688411343765362780501203105448950355660218569002841109723131616610359958225037370857228305787132892835845813088 := by decide +kernel
theorem Brow248_half : bRow248.take (248/2+1) = List.ofFn (fun i : Fin (248/2+1) => grid0FromRow wRow248 248 i.val) := by decide +kernel
theorem Brow248_reflect : ∀ a : Fin 248, 248/2<a.val → bRow248.getD a.val 0 + bRow248.getD (248-a.val) 0 = Adata 248 - (77688411343765362780501203105448950355660218569002841109723131616610359958225037370857228305787132892835845813088) := by decide +kernel
theorem Brow248_compute : bRow248 = List.ofFn (fun i : Fin 248 => grid0FromRow wRow248 248 i.val) := by
  apply browFromHalf 248 (by decide) bRow248 wRow248 wRow248_compute (by decide) Brow248_half
  rw [←Arow248_compute,Trow248_literal]
  exact Brow248_reflect
theorem Arow249_compute : Adata 249 = grid1FromRow wRow249 := Arow249_standalone
theorem Trow249_literal : totalFromRow wRow249 = 151537947971714690396004181293387362096657518434006635162943103892070762983244342001481836740809745510744595575168 := by decide +kernel
theorem Brow249_half : bRow249.take (249/2+1) = List.ofFn (fun i : Fin (249/2+1) => grid0FromRow wRow249 249 i.val) := by decide +kernel
theorem Brow249_reflect : ∀ a : Fin 249, 249/2<a.val → bRow249.getD a.val 0 + bRow249.getD (249-a.val) 0 = Adata 249 - (151537947971714690396004181293387362096657518434006635162943103892070762983244342001481836740809745510744595575168) := by decide +kernel
theorem Brow249_compute : bRow249 = List.ofFn (fun i : Fin 249 => grid0FromRow wRow249 249 i.val) := by
  apply browFromHalf 249 (by decide) bRow249 wRow249 wRow249_compute (by decide) Brow249_half
  rw [←Arow249_compute,Trow249_literal]
  exact Brow249_reflect
theorem Arow250_compute : Adata 250 = grid1FromRow wRow250 := Arow250_standalone
theorem Trow250_literal : totalFromRow wRow250 = -30910065233626688075741099881483486063488352290441309820110531140153496856351449389757656522511973242842485942400 := by decide +kernel
theorem Brow250_half : bRow250.take (250/2+1) = List.ofFn (fun i : Fin (250/2+1) => grid0FromRow wRow250 250 i.val) := by decide +kernel
theorem Brow250_reflect : ∀ a : Fin 250, 250/2<a.val → bRow250.getD a.val 0 + bRow250.getD (250-a.val) 0 = Adata 250 - (-30910065233626688075741099881483486063488352290441309820110531140153496856351449389757656522511973242842485942400) := by decide +kernel
theorem Brow250_compute : bRow250 = List.ofFn (fun i : Fin 250 => grid0FromRow wRow250 250 i.val) := by
  apply browFromHalf 250 (by decide) bRow250 wRow250 wRow250_compute (by decide) Brow250_half
  rw [←Arow250_compute,Trow250_literal]
  exact Brow250_reflect
theorem Arow251_compute : Adata 251 = grid1FromRow wRow251 := Arow251_standalone
theorem Trow251_literal : totalFromRow wRow251 = 2346299172108053627976817131721894335540820252440114023671683587636493947248767190918664435099027669037224212972 := by decide +kernel
theorem Brow251_half : bRow251.take (251/2+1) = List.ofFn (fun i : Fin (251/2+1) => grid0FromRow wRow251 251 i.val) := by decide +kernel
theorem Brow251_reflect : ∀ a : Fin 251, 251/2<a.val → bRow251.getD a.val 0 + bRow251.getD (251-a.val) 0 = Adata 251 - (2346299172108053627976817131721894335540820252440114023671683587636493947248767190918664435099027669037224212972) := by decide +kernel
theorem Brow251_compute : bRow251 = List.ofFn (fun i : Fin 251 => grid0FromRow wRow251 251 i.val) := by
  apply browFromHalf 251 (by decide) bRow251 wRow251 wRow251_compute (by decide) Brow251_half
  rw [←Arow251_compute,Trow251_literal]
  exact Brow251_reflect
theorem Arow252_compute : Adata 252 = grid1FromRow wRow252 := Arow252_standalone
theorem Trow252_literal : totalFromRow wRow252 = 11199668146443949826658024146891860996612554937022066338967328900516730727217536552086279659683157960645072243648 := by decide +kernel
theorem Brow252_half : bRow252.take (252/2+1) = List.ofFn (fun i : Fin (252/2+1) => grid0FromRow wRow252 252 i.val) := by decide +kernel
theorem Brow252_reflect : ∀ a : Fin 252, 252/2<a.val → bRow252.getD a.val 0 + bRow252.getD (252-a.val) 0 = Adata 252 - (11199668146443949826658024146891860996612554937022066338967328900516730727217536552086279659683157960645072243648) := by decide +kernel
theorem Brow252_compute : bRow252 = List.ofFn (fun i : Fin 252 => grid0FromRow wRow252 252 i.val) := by
  apply browFromHalf 252 (by decide) bRow252 wRow252 wRow252_compute (by decide) Brow252_half
  rw [←Arow252_compute,Trow252_literal]
  exact Brow252_reflect
theorem Arow253_compute : Adata 253 = grid1FromRow wRow253 := Arow253_standalone
theorem Trow253_literal : totalFromRow wRow253 = 36486397954027541083921343849253086926680616673860538421898223658290796764582488460970205623752475207205072401760 := by decide +kernel
theorem Brow253_half : bRow253.take (253/2+1) = List.ofFn (fun i : Fin (253/2+1) => grid0FromRow wRow253 253 i.val) := by decide +kernel
theorem Brow253_reflect : ∀ a : Fin 253, 253/2<a.val → bRow253.getD a.val 0 + bRow253.getD (253-a.val) 0 = Adata 253 - (36486397954027541083921343849253086926680616673860538421898223658290796764582488460970205623752475207205072401760) := by decide +kernel
theorem Brow253_compute : bRow253 = List.ofFn (fun i : Fin 253 => grid0FromRow wRow253 253 i.val) := by
  apply browFromHalf 253 (by decide) bRow253 wRow253 wRow253_compute (by decide) Brow253_half
  rw [←Arow253_compute,Trow253_literal]
  exact Brow253_reflect
theorem Arow254_compute : Adata 254 = grid1FromRow wRow254 := Arow254_standalone
theorem Trow254_literal : totalFromRow wRow254 = 280574398502218019704090729516837982782972803042008709108085725529292781226482880666086936845488482446373746379136 := by decide +kernel
theorem Brow254_half : bRow254.take (254/2+1) = List.ofFn (fun i : Fin (254/2+1) => grid0FromRow wRow254 254 i.val) := by decide +kernel
theorem Brow254_reflect : ∀ a : Fin 254, 254/2<a.val → bRow254.getD a.val 0 + bRow254.getD (254-a.val) 0 = Adata 254 - (280574398502218019704090729516837982782972803042008709108085725529292781226482880666086936845488482446373746379136) := by decide +kernel
theorem Brow254_compute : bRow254 = List.ofFn (fun i : Fin 254 => grid0FromRow wRow254 254 i.val) := by
  apply browFromHalf 254 (by decide) bRow254 wRow254 wRow254_compute (by decide) Brow254_half
  rw [←Arow254_compute,Trow254_literal]
  exact Brow254_reflect
theorem Arow255_compute : Adata 255 = grid1FromRow wRow255 := Arow255_standalone
theorem Trow255_literal : totalFromRow wRow255 = -343004753568599081694150664528145715378567021764944402659080738993596543881535396962425193060046336116491381707200 := by decide +kernel
theorem Brow255_half : bRow255.take (255/2+1) = List.ofFn (fun i : Fin (255/2+1) => grid0FromRow wRow255 255 i.val) := by decide +kernel
theorem Brow255_reflect : ∀ a : Fin 255, 255/2<a.val → bRow255.getD a.val 0 + bRow255.getD (255-a.val) 0 = Adata 255 - (-343004753568599081694150664528145715378567021764944402659080738993596543881535396962425193060046336116491381707200) := by decide +kernel
theorem Brow255_compute : bRow255 = List.ofFn (fun i : Fin 255 => grid0FromRow wRow255 255 i.val) := by
  apply browFromHalf 255 (by decide) bRow255 wRow255 wRow255_compute (by decide) Brow255_half
  rw [←Arow255_compute,Trow255_literal]
  exact Brow255_reflect
theorem Arow256_compute : Adata 256 = grid1FromRow wRow256 := Arow256_standalone
theorem Trow256_literal : totalFromRow wRow256 = -62226681437834541418310092952079095415438392076003931360999377177572144742913208912471446545766855511790730612256 := by decide +kernel
theorem Brow256_half : bRow256.take (256/2+1) = List.ofFn (fun i : Fin (256/2+1) => grid0FromRow wRow256 256 i.val) := by decide +kernel
theorem Brow256_reflect : ∀ a : Fin 256, 256/2<a.val → bRow256.getD a.val 0 + bRow256.getD (256-a.val) 0 = Adata 256 - (-62226681437834541418310092952079095415438392076003931360999377177572144742913208912471446545766855511790730612256) := by decide +kernel
theorem Brow256_compute : bRow256 = List.ofFn (fun i : Fin 256 => grid0FromRow wRow256 256 i.val) := by
  apply browFromHalf 256 (by decide) bRow256 wRow256 wRow256_compute (by decide) Brow256_half
  rw [←Arow256_compute,Trow256_literal]
  exact Brow256_reflect
#print axioms Arow241_compute
#print axioms Brow256_compute
end ATK.D256Tail.Scaled.LiteralRows
