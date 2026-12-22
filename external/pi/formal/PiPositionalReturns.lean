import Mathlib
namespace PiPositionalReturns
def intervalResidual (S : ℕ → ℤ) (a b : ℕ) : ℤ := S b - S a
theorem return_iff (S : ℕ → ℤ) (a b : ℕ) :
    intervalResidual S a b = 0 ↔ S b = S a := by
  exact sub_eq_zero
theorem composition (S : ℕ → ℤ) (a b c : ℕ) :
    intervalResidual S a c = intervalResidual S a b + intervalResidual S b c := by
  unfold intervalResidual
  ring
theorem energy_return (S : ℕ → ℤ) (a b : ℕ) (h : intervalResidual S a b = 0) :
    (S b)^2 = (S a)^2 := by
  rw [(return_iff S a b).mp h]
theorem witness_0 : (288697856 : Nat) - 279358977 + 1 = 9338880 ∧ (9338880 : Nat) = 2 * 4669440 := by decide
theorem witness_1 : (305819136 : Nat) - 301460993 + 1 = 4358144 ∧ (4358144 : Nat) = 2 * 2179072 := by decide
theorem witness_2 : (315469312 : Nat) - 314224129 + 1 = 1245184 ∧ (1245184 : Nat) = 2 * 622592 := by decide
theorem witness_3 : (319516160 : Nat) - 318270977 + 1 = 1245184 ∧ (1245184 : Nat) = 2 * 622592 := by decide
theorem witness_4 : (322317824 : Nat) - 316714497 + 1 = 5603328 ∧ (5603328 : Nat) = 2 * 2801664 := by decide
theorem witness_5 : (335703552 : Nat) - 328855041 + 1 = 6848512 ∧ (6848512 : Nat) = 2 * 3424256 := by decide
theorem witness_6 : (342552064 : Nat) - 333524481 + 1 = 9027584 ∧ (9027584 : Nat) = 2 * 4513792 := by decide
theorem witness_7 : (343485952 : Nat) - 322629121 + 1 = 20856832 ∧ (20856832 : Nat) = 2 * 10428416 := by decide
theorem witness_8 : (363408896 : Nat) - 362475009 + 1 = 933888 ∧ (933888 : Nat) = 2 * 466944 := by decide
theorem witness_9 : (373059072 : Nat) - 371813889 + 1 = 1245184 ∧ (1245184 : Nat) = 2 * 622592 := by decide
theorem witness_10 : (378973696 : Nat) - 368700929 + 1 = 10272768 ∧ (10272768 : Nat) = 2 * 5136384 := by decide
theorem witness_11 : (436252160 : Nat) - 431582721 + 1 = 4669440 ∧ (4669440 : Nat) = 2 * 2334720 := by decide
theorem witness_12 : (441232896 : Nat) - 433139201 + 1 = 8093696 ∧ (8093696 : Nat) = 2 * 4046848 := by decide
theorem witness_13 : (477031936 : Nat) - 397028865 + 1 = 80003072 ∧ (80003072 : Nat) = 2 * 40001536 := by decide
theorem witness_14 : (488549888 : Nat) - 472051201 + 1 = 16498688 ∧ (16498688 : Nat) = 2 * 8249344 := by decide
theorem witness_15 : (490728960 : Nat) - 420998657 + 1 = 69730304 ∧ (69730304 : Nat) = 2 * 34865152 := by decide
theorem witness_16 : (503180800 : Nat) - 413838849 + 1 = 89341952 ∧ (89341952 : Nat) = 2 * 44670976 := by decide
theorem witness_17 : (505359872 : Nat) - 418508289 + 1 = 86851584 ∧ (86851584 : Nat) = 2 * 43425792 := by decide
theorem witness_18 : (510963200 : Nat) - 489483777 + 1 = 21479424 ∧ (21479424 : Nat) = 2 * 10739712 := by decide
theorem witness_19 : (511897088 : Nat) - 469560833 + 1 = 42336256 ∧ (42336256 : Nat) = 2 * 21168128 := by decide
theorem witness_20 : (514387456 : Nat) - 513142273 + 1 = 1245184 ∧ (1245184 : Nat) = 2 * 622592 := by decide
theorem witness_21 : (516566528 : Nat) - 421309953 + 1 = 95256576 ∧ (95256576 : Nat) = 2 * 47628288 := by decide
theorem witness_22 : (522481152 : Nat) - 428158465 + 1 = 94322688 ∧ (94322688 : Nat) = 2 * 47161344 := by decide
theorem witness_23 : (525594112 : Nat) - 416951809 + 1 = 108642304 ∧ (108642304 : Nat) = 2 * 54321152 := by decide
theorem witness_24 : (526839296 : Nat) - 474230273 + 1 = 52609024 ∧ (52609024 : Nat) = 2 * 26304512 := by decide
theorem witness_25 : (527461888 : Nat) - 519056897 + 1 = 8404992 ∧ (8404992 : Nat) = 2 * 4202496 := by decide
theorem witness_26 : (540225024 : Nat) - 519679489 + 1 = 20545536 ∧ (20545536 : Nat) = 2 * 10272768 := by decide
theorem witness_27 : (542715392 : Nat) - 472673793 + 1 = 70041600 ∧ (70041600 : Nat) = 2 * 35020800 := by decide
theorem witness_28 : (544894464 : Nat) - 533999105 + 1 = 10895360 ∧ (10895360 : Nat) = 2 * 5447680 := by decide
theorem witness_29 : (548318720 : Nat) - 425668097 + 1 = 122650624 ∧ (122650624 : Nat) = 2 * 61325312 := by decide
theorem witness_30 : (549252608 : Nat) - 533687809 + 1 = 15564800 ∧ (15564800 : Nat) = 2 * 7782400 := by decide
theorem witness_31 : (563883520 : Nat) - 434384385 + 1 = 129499136 ∧ (129499136 : Nat) = 2 * 64749568 := by decide
theorem witness_32 : (570109440 : Nat) - 554233345 + 1 = 15876096 ∧ (15876096 : Nat) = 2 * 7938048 := by decide
theorem witness_33 : (589409792 : Nat) - 448392705 + 1 = 141017088 ∧ (141017088 : Nat) = 2 * 70508544 := by decide
theorem witness_34 : (591588864 : Nat) - 577269249 + 1 = 14319616 ∧ (14319616 : Nat) = 2 * 7159808 := by decide
theorem witness_35 : (592211456 : Nat) - 591277569 + 1 = 933888 ∧ (933888 : Nat) = 2 * 466944 := by decide
theorem witness_36 : (593145344 : Nat) - 590654977 + 1 = 2490368 ∧ (2490368 : Nat) = 2 * 1245184 := by decide
theorem witness_37 : (599059968 : Nat) - 593456641 + 1 = 5603328 ∧ (5603328 : Nat) = 2 * 2801664 := by decide
theorem witness_38 : (607464960 : Nat) - 595013121 + 1 = 12451840 ∧ (12451840 : Nat) = 2 * 6225920 := by decide
theorem witness_39 : (615869952 : Nat) - 452439553 + 1 = 163430400 ∧ (163430400 : Nat) = 2 * 81715200 := by decide
theorem witness_40 : (619294208 : Nat) - 448704001 + 1 = 170590208 ∧ (170590208 : Nat) = 2 * 85295104 := by decide
theorem witness_41 : (631746048 : Nat) - 561704449 + 1 = 70041600 ∧ (70041600 : Nat) = 2 * 35020800 := by decide
theorem witness_42 : (637971968 : Nat) - 417885697 + 1 = 220086272 ∧ (220086272 : Nat) = 2 * 110043136 := by decide
theorem witness_43 : (641396224 : Nat) - 538668545 + 1 = 102727680 ∧ (102727680 : Nat) = 2 * 51363840 := by decide
theorem witness_44 : (644197888 : Nat) - 486993409 + 1 = 157204480 ∧ (157204480 : Nat) = 2 * 78602240 := by decide
theorem witness_45 : (651046400 : Nat) - 650423809 + 1 = 622592 ∧ (622592 : Nat) = 2 * 311296 := by decide
theorem witness_46 : (655404544 : Nat) - 648867329 + 1 = 6537216 ∧ (6537216 : Nat) = 2 * 3268608 := by decide
theorem witness_47 : (658828800 : Nat) - 494775809 + 1 = 164052992 ∧ (164052992 : Nat) = 2 * 82026496 := by decide
theorem witness_48 : (674082304 : Nat) - 393915905 + 1 = 280166400 ∧ (280166400 : Nat) = 2 * 140083200 := by decide
theorem witness_49 : (679996928 : Nat) - 657583617 + 1 = 22413312 ∧ (22413312 : Nat) = 2 * 11206656 := by decide
theorem witness_50 : (682798592 : Nat) - 679063041 + 1 = 3735552 ∧ (3735552 : Nat) = 2 * 1867776 := by decide
theorem witness_51 : (683109888 : Nat) - 499756545 + 1 = 183353344 ∧ (183353344 : Nat) = 2 * 91676672 := by decide
theorem witness_52 : (683421184 : Nat) - 492596737 + 1 = 190824448 ∧ (190824448 : Nat) = 2 * 95412224 := by decide
theorem witness_53 : (684977664 : Nat) - 500067841 + 1 = 184909824 ∧ (184909824 : Nat) = 2 * 92454912 := by decide
theorem witness_54 : (686534144 : Nat) - 413216257 + 1 = 273317888 ∧ (273317888 : Nat) = 2 * 136658944 := by decide
theorem witness_55 : (688401920 : Nat) - 499445249 + 1 = 188956672 ∧ (188956672 : Nat) = 2 * 94478336 := by decide
theorem witness_56 : (691826176 : Nat) - 653848065 + 1 = 37978112 ∧ (37978112 : Nat) = 2 * 18989056 := by decide
theorem witness_57 : (693382656 : Nat) - 398585345 + 1 = 294797312 ∧ (294797312 : Nat) = 2 * 147398656 := by decide
theorem witness_58 : (695561728 : Nat) - 479833601 + 1 = 215728128 ∧ (215728128 : Nat) = 2 * 107864064 := by decide
theorem witness_59 : (698363392 : Nat) - 669101569 + 1 = 29261824 ∧ (29261824 : Nat) = 2 * 14630912 := by decide
theorem witness_60 : (710815232 : Nat) - 706145793 + 1 = 4669440 ∧ (4669440 : Nat) = 2 * 2334720 := by decide
theorem witness_61 : (712060416 : Nat) - 705523201 + 1 = 6537216 ∧ (6537216 : Nat) = 2 * 3268608 := by decide
theorem witness_62 : (713928192 : Nat) - 659762689 + 1 = 54165504 ∧ (54165504 : Nat) = 2 * 27082752 := by decide
theorem witness_63 : (714239488 : Nat) - 693071361 + 1 = 21168128 ∧ (21168128 : Nat) = 2 * 10584064 := by decide
theorem witness_64 : (715795968 : Nat) - 644509185 + 1 = 71286784 ∧ (71286784 : Nat) = 2 * 35643392 := by decide
theorem witness_65 : (716729856 : Nat) - 500690433 + 1 = 216039424 ∧ (216039424 : Nat) = 2 * 108019712 := by decide
theorem witness_66 : (717663744 : Nat) - 412282369 + 1 = 305381376 ∧ (305381376 : Nat) = 2 * 152690688 := by decide
theorem witness_67 : (717975040 : Nat) - 499445249 + 1 = 218529792 ∧ (218529792 : Nat) = 2 * 109264896 := by decide
theorem witness_68 : (717975040 : Nat) - 688401921 + 1 = 29573120 ∧ (29573120 : Nat) = 2 * 14786560 := by decide
theorem witness_69 : (727002624 : Nat) - 411659777 + 1 = 315342848 ∧ (315342848 : Nat) = 2 * 157671424 := by decide
theorem witness_70 : (727936512 : Nat) - 715173377 + 1 = 12763136 ∧ (12763136 : Nat) = 2 * 6381568 := by decide
theorem witness_71 : (728870400 : Nat) - 680308225 + 1 = 48562176 ∧ (48562176 : Nat) = 2 * 24281088 := by decide
theorem witness_72 : (731983360 : Nat) - 529952257 + 1 = 202031104 ∧ (202031104 : Nat) = 2 * 101015552 := by decide
theorem witness_73 : (737586688 : Nat) - 727625217 + 1 = 9961472 ∧ (9961472 : Nat) = 2 * 4980736 := by decide
theorem witness_74 : (738520576 : Nat) - 697740801 + 1 = 40779776 ∧ (40779776 : Nat) = 2 * 20389888 := by decide
theorem witness_75 : (739143168 : Nat) - 738831873 + 1 = 311296 ∧ (311296 : Nat) = 2 * 155648 := by decide
theorem witness_76 : (739765760 : Nat) - 697740801 + 1 = 42024960 ∧ (42024960 : Nat) = 2 * 21012480 := by decide
theorem witness_77 : (739765760 : Nat) - 738520577 + 1 = 1245184 ∧ (1245184 : Nat) = 2 * 622592 := by decide
theorem witness_78 : (741944832 : Nat) - 402320897 + 1 = 339623936 ∧ (339623936 : Nat) = 2 * 169811968 := by decide
theorem witness_79 : (744123904 : Nat) - 392048129 + 1 = 352075776 ∧ (352075776 : Nat) = 2 * 176037888 := by decide
theorem witness_80 : (750349824 : Nat) - 746614273 + 1 = 3735552 ∧ (3735552 : Nat) = 2 * 1867776 := by decide
theorem witness_81 : (752840192 : Nat) - 741010945 + 1 = 11829248 ∧ (11829248 : Nat) = 2 * 5914624 := by decide
theorem witness_82 : (755019264 : Nat) - 700853761 + 1 = 54165504 ∧ (54165504 : Nat) = 2 * 27082752 := by decide
theorem witness_83 : (755330560 : Nat) - 402632193 + 1 = 352698368 ∧ (352698368 : Nat) = 2 * 176349184 := by decide
theorem witness_84 : (755953152 : Nat) - 755641857 + 1 = 311296 ∧ (311296 : Nat) = 2 * 155648 := by decide
theorem witness_85 : (769027584 : Nat) - 665054721 + 1 = 103972864 ∧ (103972864 : Nat) = 2 * 51986432 := by decide
theorem witness_86 : (769961472 : Nat) - 394538497 + 1 = 375422976 ∧ (375422976 : Nat) = 2 * 187711488 := by decide
theorem witness_87 : (780856832 : Nat) - 699297281 + 1 = 81559552 ∧ (81559552 : Nat) = 2 * 40779776 := by decide
theorem witness_88 : (785526272 : Nat) - 484191745 + 1 = 301334528 ∧ (301334528 : Nat) = 2 * 150667264 := by decide
theorem witness_89 : (787705344 : Nat) - 672214529 + 1 = 115490816 ∧ (115490816 : Nat) = 2 * 57745408 := by decide
theorem witness_90 : (789261824 : Nat) - 706768385 + 1 = 82493440 ∧ (82493440 : Nat) = 2 * 41246720 := by decide
theorem witness_91 : (797666816 : Nat) - 503803393 + 1 = 293863424 ∧ (293863424 : Nat) = 2 * 146931712 := by decide
theorem witness_92 : (798600704 : Nat) - 517500417 + 1 = 281100288 ∧ (281100288 : Nat) = 2 * 140550144 := by decide
theorem witness_93 : (799223296 : Nat) - 548941313 + 1 = 250281984 ∧ (250281984 : Nat) = 2 * 125140992 := by decide
theorem witness_94 : (799845888 : Nat) - 640151041 + 1 = 159694848 ∧ (159694848 : Nat) = 2 * 79847424 := by decide
theorem witness_95 : (801091072 : Nat) - 732605953 + 1 = 68485120 ∧ (68485120 : Nat) = 2 * 34242560 := by decide
theorem witness_96 : (802647552 : Nat) - 427535873 + 1 = 375111680 ∧ (375111680 : Nat) = 2 * 187555840 := by decide
theorem witness_97 : (804515328 : Nat) - 506605057 + 1 = 297910272 ∧ (297910272 : Nat) = 2 * 148955136 := by decide
theorem witness_98 : (808562176 : Nat) - 726068737 + 1 = 82493440 ∧ (82493440 : Nat) = 2 * 41246720 := by decide
theorem witness_99 : (815099392 : Nat) - 495709697 + 1 = 319389696 ∧ (319389696 : Nat) = 2 * 159694848 := by decide
theorem witness_100 : (819146240 : Nat) - 737275393 + 1 = 81870848 ∧ (81870848 : Nat) = 2 * 40935424 := by decide
theorem witness_101 : (822570496 : Nat) - 657583617 + 1 = 164986880 ∧ (164986880 : Nat) = 2 * 82493440 := by decide
theorem witness_102 : (822570496 : Nat) - 679996929 + 1 = 142573568 ∧ (142573568 : Nat) = 2 * 71286784 := by decide
theorem witness_103 : (823193088 : Nat) - 649489921 + 1 = 173703168 ∧ (173703168 : Nat) = 2 * 86851584 := by decide
#print axioms return_iff
#print axioms composition
#print axioms energy_return
#print axioms witness_0
#print axioms witness_1
#print axioms witness_2
#print axioms witness_3
#print axioms witness_4
#print axioms witness_5
#print axioms witness_6
#print axioms witness_7
#print axioms witness_8
#print axioms witness_9
#print axioms witness_10
#print axioms witness_11
#print axioms witness_12
#print axioms witness_13
#print axioms witness_14
#print axioms witness_15
#print axioms witness_16
#print axioms witness_17
#print axioms witness_18
#print axioms witness_19
#print axioms witness_20
#print axioms witness_21
#print axioms witness_22
#print axioms witness_23
#print axioms witness_24
#print axioms witness_25
#print axioms witness_26
#print axioms witness_27
#print axioms witness_28
#print axioms witness_29
#print axioms witness_30
#print axioms witness_31
#print axioms witness_32
#print axioms witness_33
#print axioms witness_34
#print axioms witness_35
#print axioms witness_36
#print axioms witness_37
#print axioms witness_38
#print axioms witness_39
#print axioms witness_40
#print axioms witness_41
#print axioms witness_42
#print axioms witness_43
#print axioms witness_44
#print axioms witness_45
#print axioms witness_46
#print axioms witness_47
#print axioms witness_48
#print axioms witness_49
#print axioms witness_50
#print axioms witness_51
#print axioms witness_52
#print axioms witness_53
#print axioms witness_54
#print axioms witness_55
#print axioms witness_56
#print axioms witness_57
#print axioms witness_58
#print axioms witness_59
#print axioms witness_60
#print axioms witness_61
#print axioms witness_62
#print axioms witness_63
#print axioms witness_64
#print axioms witness_65
#print axioms witness_66
#print axioms witness_67
#print axioms witness_68
#print axioms witness_69
#print axioms witness_70
#print axioms witness_71
#print axioms witness_72
#print axioms witness_73
#print axioms witness_74
#print axioms witness_75
#print axioms witness_76
#print axioms witness_77
#print axioms witness_78
#print axioms witness_79
#print axioms witness_80
#print axioms witness_81
#print axioms witness_82
#print axioms witness_83
#print axioms witness_84
#print axioms witness_85
#print axioms witness_86
#print axioms witness_87
#print axioms witness_88
#print axioms witness_89
#print axioms witness_90
#print axioms witness_91
#print axioms witness_92
#print axioms witness_93
#print axioms witness_94
#print axioms witness_95
#print axioms witness_96
#print axioms witness_97
#print axioms witness_98
#print axioms witness_99
#print axioms witness_100
#print axioms witness_101
#print axioms witness_102
#print axioms witness_103
end PiPositionalReturns
