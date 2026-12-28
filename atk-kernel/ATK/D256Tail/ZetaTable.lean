import ATK.D256Tail.TableConcrete
namespace ATK.D256Tail.Scaled
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def zetaTable : List IV := [
  ⟨644934066848226436467000000000,644934066848226436484000000000⟩,
  ⟨202056903159580075629172178195,202056903159608496037612945475⟩,
  ⟨82323233711109816020725061271,82323233711166603973576665947⟩,
  ⟨36927755143355830584689803400,36927755143384114056496104772⟩,
  ⟨17343061984447397675720011111,17343061984450909132562243532⟩,
  ⟨8349277381921978144443443817,8349277381923706923433857117⟩,
  ⟨4077356197942738057242079644,4077356197946078741632624464⟩,
  ⟨2008392826070952353130324676,2008392826095760327071698882⟩,
  ⟨994575127817742421947336146,994575127818506346192997442⟩,
  ⟨494188604103315914425349250,494188604144662059921090168⟩,
  ⟨246086553307090185508910602,246086553309605184834141721⟩,
  ⟨122713347578432307325961353,122713347578585335297806182⟩,
  ⟨61248135058701457669833516,61248135058710771607693541⟩,
  ⟨30588236303951836225119134,30588236317070497203452161⟩,
  ⟨15282259408306632650421646,15282259409877617562473995⟩,
  ⟨7637197637860935722287314,7637197638049251606728887⟩,
  ⟨3817293264995474923584997,3817293265018070631826278⟩,
  ⟨1908212716553448391795281,1908212716556162207791169⟩,
  ⟨953962033872741006244593,953962033873067249413194⟩,
  ⟨476932986787800274525206,476932986787839529980442⟩,
  ⟨238450502400298991108319,238450513127752488405087⟩,
  ⟨119219925899185399833129,119219928463912148051678⟩,
  ⟨59608189037912996819834,59608189652129024437315⟩,
  ⟨29803503511959940250047,29803503659290626200071⟩,
  ⟨14901554827822198030783,14901554863215117090791⟩,
  ⟨7450711789726030167045,7450711798240396178011⟩,
  ⟨3725334024766419467026,3725334026817417004187⟩,
  ⟨1862659723508611537843,1862659724003288118639⟩,
  ⟨931327432418775000374,931327432538225974268⟩,
  ⟨465662906503198689990,465662906532074956532⟩,
  ⟨232831183367614400325,232831183374602325688⟩,
  ⟨116415501726997928929,116415501728690652650⟩,
  ⟨58207720879025547697,58207720879435970041⟩,
  ⟨29103850444970703216,29103850445070303625⟩,
  ⟨14551921891041925234,14551921891066116362⟩,
  ⟨7275959835057469161,7275959835063349430⟩,
  ⟨3637979547378648808,3637979547380079239⟩,
  ⟨1818989650307065468,1818989650307413686⟩,
  ⟨909494784026388830,909494784026473659⟩,
  ⟨454747378304215381,454747378304236062⟩,
  ⟨227373684582465245,227373684582470292⟩,
  ⟨113686840768022782,113686840768024016⟩,
  ⟨56843418931654382,59487298807822342⟩,
  ⟨28421709453482748,29713605313604191⟩,
  ⟨14210854722723963,14842448258099871⟩,
  ⟨7105427360053814,7414358981844524⟩,
  ⟨3552713679600708,3703892984281374⟩,
  ⟨1776356839661429,1850371707708595⟩,
  ⟨888178419785407,924430600096050⟩,
  ⟨444089209877921,461852778244066⟩,
  ⟨222044604934135,230752236490720⟩,
  ⟨111022302465491,115292391018767⟩,
  ⟨55511151232230,57605911655080⟩,
  ⟨27755575615946,28783559897690⟩,
  ⟨13877787807918,14382434637191⟩,
  ⟨6938893903941,7186711543334⟩,
  ⟨3469446951964,3591181932725⟩,
  ⟨1734723475979,1794541526873⟩,
  ⟨867361737989,896763830803⟩,
  ⟨433680868994,448136897962⟩]
def zetaLookup (j : ℕ) : IV := zetaTable.getD j (zetaFixed j)
theorem zetaRow_0 : zetaLookup 0 = zetaFixed 0 := by decide +kernel
theorem zetaRow_1 : zetaLookup 1 = zetaFixed 1 := by decide +kernel
theorem zetaRow_2 : zetaLookup 2 = zetaFixed 2 := by decide +kernel
theorem zetaRow_3 : zetaLookup 3 = zetaFixed 3 := by decide +kernel
theorem zetaRow_4 : zetaLookup 4 = zetaFixed 4 := by decide +kernel
theorem zetaRow_5 : zetaLookup 5 = zetaFixed 5 := by decide +kernel
theorem zetaRow_6 : zetaLookup 6 = zetaFixed 6 := by decide +kernel
theorem zetaRow_7 : zetaLookup 7 = zetaFixed 7 := by decide +kernel
theorem zetaRow_8 : zetaLookup 8 = zetaFixed 8 := by decide +kernel
theorem zetaRow_9 : zetaLookup 9 = zetaFixed 9 := by decide +kernel
theorem zetaRow_10 : zetaLookup 10 = zetaFixed 10 := by decide +kernel
theorem zetaRow_11 : zetaLookup 11 = zetaFixed 11 := by decide +kernel
theorem zetaRow_12 : zetaLookup 12 = zetaFixed 12 := by decide +kernel
theorem zetaRow_13 : zetaLookup 13 = zetaFixed 13 := by decide +kernel
theorem zetaRow_14 : zetaLookup 14 = zetaFixed 14 := by decide +kernel
theorem zetaRow_15 : zetaLookup 15 = zetaFixed 15 := by decide +kernel
theorem zetaRow_16 : zetaLookup 16 = zetaFixed 16 := by decide +kernel
theorem zetaRow_17 : zetaLookup 17 = zetaFixed 17 := by decide +kernel
theorem zetaRow_18 : zetaLookup 18 = zetaFixed 18 := by decide +kernel
theorem zetaRow_19 : zetaLookup 19 = zetaFixed 19 := by decide +kernel
theorem zetaRow_20 : zetaLookup 20 = zetaFixed 20 := by decide +kernel
theorem zetaRow_21 : zetaLookup 21 = zetaFixed 21 := by decide +kernel
theorem zetaRow_22 : zetaLookup 22 = zetaFixed 22 := by decide +kernel
theorem zetaRow_23 : zetaLookup 23 = zetaFixed 23 := by decide +kernel
theorem zetaRow_24 : zetaLookup 24 = zetaFixed 24 := by decide +kernel
theorem zetaRow_25 : zetaLookup 25 = zetaFixed 25 := by decide +kernel
theorem zetaRow_26 : zetaLookup 26 = zetaFixed 26 := by decide +kernel
theorem zetaRow_27 : zetaLookup 27 = zetaFixed 27 := by decide +kernel
theorem zetaRow_28 : zetaLookup 28 = zetaFixed 28 := by decide +kernel
theorem zetaRow_29 : zetaLookup 29 = zetaFixed 29 := by decide +kernel
theorem zetaRow_30 : zetaLookup 30 = zetaFixed 30 := by decide +kernel
theorem zetaRow_31 : zetaLookup 31 = zetaFixed 31 := by decide +kernel
theorem zetaRow_32 : zetaLookup 32 = zetaFixed 32 := by decide +kernel
theorem zetaRow_33 : zetaLookup 33 = zetaFixed 33 := by decide +kernel
theorem zetaRow_34 : zetaLookup 34 = zetaFixed 34 := by decide +kernel
theorem zetaRow_35 : zetaLookup 35 = zetaFixed 35 := by decide +kernel
theorem zetaRow_36 : zetaLookup 36 = zetaFixed 36 := by decide +kernel
theorem zetaRow_37 : zetaLookup 37 = zetaFixed 37 := by decide +kernel
theorem zetaRow_38 : zetaLookup 38 = zetaFixed 38 := by decide +kernel
theorem zetaRow_39 : zetaLookup 39 = zetaFixed 39 := by decide +kernel
theorem zetaRow_40 : zetaLookup 40 = zetaFixed 40 := by decide +kernel
theorem zetaRow_41 : zetaLookup 41 = zetaFixed 41 := by decide +kernel
theorem zetaRow_42 : zetaLookup 42 = zetaFixed 42 := by decide +kernel
theorem zetaRow_43 : zetaLookup 43 = zetaFixed 43 := by decide +kernel
theorem zetaRow_44 : zetaLookup 44 = zetaFixed 44 := by decide +kernel
theorem zetaRow_45 : zetaLookup 45 = zetaFixed 45 := by decide +kernel
theorem zetaRow_46 : zetaLookup 46 = zetaFixed 46 := by decide +kernel
theorem zetaRow_47 : zetaLookup 47 = zetaFixed 47 := by decide +kernel
theorem zetaRow_48 : zetaLookup 48 = zetaFixed 48 := by decide +kernel
theorem zetaRow_49 : zetaLookup 49 = zetaFixed 49 := by decide +kernel
theorem zetaRow_50 : zetaLookup 50 = zetaFixed 50 := by decide +kernel
theorem zetaRow_51 : zetaLookup 51 = zetaFixed 51 := by decide +kernel
theorem zetaRow_52 : zetaLookup 52 = zetaFixed 52 := by decide +kernel
theorem zetaRow_53 : zetaLookup 53 = zetaFixed 53 := by decide +kernel
theorem zetaRow_54 : zetaLookup 54 = zetaFixed 54 := by decide +kernel
theorem zetaRow_55 : zetaLookup 55 = zetaFixed 55 := by decide +kernel
theorem zetaRow_56 : zetaLookup 56 = zetaFixed 56 := by decide +kernel
theorem zetaRow_57 : zetaLookup 57 = zetaFixed 57 := by decide +kernel
theorem zetaRow_58 : zetaLookup 58 = zetaFixed 58 := by decide +kernel
theorem zetaRow_59 : zetaLookup 59 = zetaFixed 59 := by decide +kernel
theorem zetaLookup_correct (j : ℕ) : mem precision (ztail j) (zetaLookup j) := by
  by_cases hj : j<60
  · interval_cases j <;> first
    | rw [zetaRow_0]; exact zetaFixed_correct _
    | rw [zetaRow_1]; exact zetaFixed_correct _
    | rw [zetaRow_2]; exact zetaFixed_correct _
    | rw [zetaRow_3]; exact zetaFixed_correct _
    | rw [zetaRow_4]; exact zetaFixed_correct _
    | rw [zetaRow_5]; exact zetaFixed_correct _
    | rw [zetaRow_6]; exact zetaFixed_correct _
    | rw [zetaRow_7]; exact zetaFixed_correct _
    | rw [zetaRow_8]; exact zetaFixed_correct _
    | rw [zetaRow_9]; exact zetaFixed_correct _
    | rw [zetaRow_10]; exact zetaFixed_correct _
    | rw [zetaRow_11]; exact zetaFixed_correct _
    | rw [zetaRow_12]; exact zetaFixed_correct _
    | rw [zetaRow_13]; exact zetaFixed_correct _
    | rw [zetaRow_14]; exact zetaFixed_correct _
    | rw [zetaRow_15]; exact zetaFixed_correct _
    | rw [zetaRow_16]; exact zetaFixed_correct _
    | rw [zetaRow_17]; exact zetaFixed_correct _
    | rw [zetaRow_18]; exact zetaFixed_correct _
    | rw [zetaRow_19]; exact zetaFixed_correct _
    | rw [zetaRow_20]; exact zetaFixed_correct _
    | rw [zetaRow_21]; exact zetaFixed_correct _
    | rw [zetaRow_22]; exact zetaFixed_correct _
    | rw [zetaRow_23]; exact zetaFixed_correct _
    | rw [zetaRow_24]; exact zetaFixed_correct _
    | rw [zetaRow_25]; exact zetaFixed_correct _
    | rw [zetaRow_26]; exact zetaFixed_correct _
    | rw [zetaRow_27]; exact zetaFixed_correct _
    | rw [zetaRow_28]; exact zetaFixed_correct _
    | rw [zetaRow_29]; exact zetaFixed_correct _
    | rw [zetaRow_30]; exact zetaFixed_correct _
    | rw [zetaRow_31]; exact zetaFixed_correct _
    | rw [zetaRow_32]; exact zetaFixed_correct _
    | rw [zetaRow_33]; exact zetaFixed_correct _
    | rw [zetaRow_34]; exact zetaFixed_correct _
    | rw [zetaRow_35]; exact zetaFixed_correct _
    | rw [zetaRow_36]; exact zetaFixed_correct _
    | rw [zetaRow_37]; exact zetaFixed_correct _
    | rw [zetaRow_38]; exact zetaFixed_correct _
    | rw [zetaRow_39]; exact zetaFixed_correct _
    | rw [zetaRow_40]; exact zetaFixed_correct _
    | rw [zetaRow_41]; exact zetaFixed_correct _
    | rw [zetaRow_42]; exact zetaFixed_correct _
    | rw [zetaRow_43]; exact zetaFixed_correct _
    | rw [zetaRow_44]; exact zetaFixed_correct _
    | rw [zetaRow_45]; exact zetaFixed_correct _
    | rw [zetaRow_46]; exact zetaFixed_correct _
    | rw [zetaRow_47]; exact zetaFixed_correct _
    | rw [zetaRow_48]; exact zetaFixed_correct _
    | rw [zetaRow_49]; exact zetaFixed_correct _
    | rw [zetaRow_50]; exact zetaFixed_correct _
    | rw [zetaRow_51]; exact zetaFixed_correct _
    | rw [zetaRow_52]; exact zetaFixed_correct _
    | rw [zetaRow_53]; exact zetaFixed_correct _
    | rw [zetaRow_54]; exact zetaFixed_correct _
    | rw [zetaRow_55]; exact zetaFixed_correct _
    | rw [zetaRow_56]; exact zetaFixed_correct _
    | rw [zetaRow_57]; exact zetaFixed_correct _
    | rw [zetaRow_58]; exact zetaFixed_correct _
    | rw [zetaRow_59]; exact zetaFixed_correct _
  · unfold zetaLookup
    rw [List.getD_eq_default]
    · exact zetaFixed_correct j
    · simpa [zetaTable] using Nat.le_of_not_gt hj
#print axioms zetaLookup_correct
end ATK.D256Tail.Scaled
