# P04 semantic extraction evidence — groups 01–03

Direct Railway runtime logs; direct syntactic dependencies, not a transitive dependency graph. No terminal certificate. SD-R01–06 formal review pending retrieval of normative rules.

## Group 1
Deployment: 6921899f-01a5-4546-a249-0a1bcfc19ce6

Source commit: b81cb6ad7f4ecea2e2d06e94d62404140facdb72

### encFC_nil
Empty-word encoding.

```text
2026-12-09T17:47:15.970759186Z P04_TYPE_DEPS ATK.TranscodificadoresFC.encFC_nil: Eq,List,Bool,ATK.IntegracaoFCPNP.encFC,List.nil
2026-12-09T17:47:15.970780156Z P04_BODY_DEPS ATK.TranscodificadoresFC.encFC_nil: rfl,List,Bool,ATK.IntegracaoFCPNP.encFC,List.nil
2026-12-09T17:47:15.970758476Z 'ATK.TranscodificadoresFC.encFC_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### encFC_cons
Cons encoding equation.

```text
2026-12-09T17:47:15.970817626Z P04_TYPE_DEPS ATK.TranscodificadoresFC.encFC_cons: Bool,ATK.LigacaoPNP.Palavra,Eq,List,ATK.IntegracaoFCPNP.encFC,List.cons,Bool.true,Bool.false
2026-12-09T17:47:15.970818766Z P04_BODY_DEPS ATK.TranscodificadoresFC.encFC_cons: Bool,ATK.LigacaoPNP.Palavra,rfl,List,ATK.IntegracaoFCPNP.encFC,List.cons
2026-12-09T17:47:15.970816566Z 'ATK.TranscodificadoresFC.encFC_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### length_encFC
Encoded length relation.

```text
2026-12-09T17:47:15.970863086Z P04_TYPE_DEPS ATK.TranscodificadoresFC.length_encFC: ATK.LigacaoPNP.Palavra,Eq,Nat,List.length,Bool,ATK.IntegracaoFCPNP.encFC,HMul.hMul,instHMul,instMulNat,OfNat.ofNat,instOfNatNat
2026-12-09T17:47:15.970864196Z P04_BODY_DEPS ATK.TranscodificadoresFC.length_encFC: ATK.LigacaoPNP.Palavra,List.brecOn,Bool,Eq,Nat,List.length,ATK.IntegracaoFCPNP.encFC,HMul.hMul,instHMul,instMulNat,OfNat.ofNat,instOfNatNat,ATK.TranscodificadoresFC.length_encFC._f
2026-12-09T17:47:15.970842096Z 'ATK.TranscodificadoresFC.length_encFC' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### encFCPar_eq
Pair encoding equation.

```text
2026-12-09T17:47:15.970928966Z P04_TYPE_DEPS ATK.TranscodificadoresFC.encFCPar_eq: ATK.LigacaoPNP.Palavra,Eq,List,Bool,ATK.IntegracaoFCPNP.encFCPar,Prod.mk,HAppend.hAppend,instHAppendOfAppend,List.instAppend,ATK.FC.BitstringEncoding.delimit,ATK.IntegracaoFCPNP.encFC
2026-12-09T17:47:15.970930066Z P04_BODY_DEPS ATK.TranscodificadoresFC.encFCPar_eq: ATK.LigacaoPNP.Palavra,rfl,List,Bool,ATK.IntegracaoFCPNP.encFCPar,Prod.mk
2026-12-09T17:47:15.970900996Z 'ATK.TranscodificadoresFC.encFCPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### delimit_encFC_nil
Delimiter of empty encoding.

```text
2026-12-09T17:47:15.970933166Z P04_TYPE_DEPS ATK.TranscodificadoresFC.delimit_encFC_nil: Eq,List,Bool,ATK.FC.BitstringEncoding.delimit,ATK.IntegracaoFCPNP.encFC,List.nil,List.cons,Bool.false
2026-12-09T17:47:15.970933856Z P04_BODY_DEPS ATK.TranscodificadoresFC.delimit_encFC_nil: rfl,List,Bool,ATK.FC.BitstringEncoding.delimit,ATK.IntegracaoFCPNP.encFC,List.nil
2026-12-09T17:47:15.970932246Z 'ATK.TranscodificadoresFC.delimit_encFC_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Marker: 2026-12-09T17:47:16.472663036Z P04_GROUP01_EXTRACTED

## Group 2
Deployment: 55e6b452-4058-4b83-a6e8-ab0f37668bb3

Source commit: ca3d2170089541949718ec5adb23d96a082e7ddc

### deBits
Binary decoding.

```text
2026-12-09T18:10:17.081309885Z P04_TYPE_DEPS ATK.SATemNP.deBits: List,Bool,Nat
2026-12-09T18:10:17.081396475Z P04_BODY_DEPS ATK.SATemNP.deBits: List,Bool,List.brecOn,Nat,ATK.SATemNP.deBits._f
2026-12-09T18:10:17.081309315Z 'ATK.SATemNP.deBits' does not depend on any axioms
```

### Canonica
Canonical binary representation predicate.

```text
2026-12-09T18:10:17.081399245Z P04_TYPE_DEPS ATK.SATemNP.Canonica: List,Bool
2026-12-09T18:10:17.081509535Z P04_BODY_DEPS ATK.SATemNP.Canonica: List,Bool,Or,Eq,List.nil,Option,List.getLast?,Option.some,Bool.true
2026-12-09T18:10:17.081398945Z 'ATK.SATemNP.Canonica' does not depend on any axioms
```

### deBits_bits
Decoding Nat.bits recovers n.

```text
2026-12-09T18:10:17.081655725Z P04_TYPE_DEPS ATK.SATemNP.deBits_bits: Nat,Eq,ATK.SATemNP.deBits,Nat.bits
2026-12-09T18:10:17.081658295Z P04_BODY_DEPS ATK.SATemNP.deBits_bits: Nat,Nat.binaryRec',Eq,ATK.SATemNP.deBits,Nat.bits,of_eq_true,OfNat.ofNat,instOfNatNat,Eq.trans,True,congrFun',congrArg,List.nil,Bool,List,Nat.zero_bits,ATK.SATemNP.deBits.eq_1,eq_self,Bool.true,Eq.mpr,Nat.bit,List.cons,id,Nat.bits_append_bit,ATK.SATemNP.deBits.eq_2,Eq.refl
2026-12-09T18:10:17.081511545Z 'ATK.SATemNP.deBits_bits' depends on axioms: [propext, Quot.sound]
```

### canonica_bits
Nat.bits is canonical.

```text
2026-12-09T18:10:17.081770085Z P04_TYPE_DEPS ATK.SATemNP.canonica_bits: Nat,ATK.SATemNP.Canonica,Nat.bits
2026-12-09T18:10:17.081985884Z P04_BODY_DEPS ATK.SATemNP.canonica_bits: Nat,Nat.binaryRec',ATK.SATemNP.Canonica,Nat.bits,Or.inl,Eq,List,Bool,OfNat.ofNat,instOfNatNat,List.nil,Option,List.getLast?,Option.some,Bool.true,of_eq_true,Eq.trans,True,congrFun',congrArg,Nat.zero_bits,eq_self,Or.inr,Nat.bit,Eq.mpr,List.cons,id,Nat.bits_append_bit,Or.casesOn,Decidable.byContradiction,instDecidableEqNat,Not,ATK.SATemNP.deBits,ATK.SATemNP.deBits_bits,Eq.symm,Eq.mp,List.casesOn,False.elim,False,eq_false',Option.none,noConfusion_of_Nat,Option.ctorIdx,List.getLast?_cons_cons,Eq.refl
2026-12-09T18:10:17.081769015Z 'ATK.SATemNP.canonica_bits' depends on axioms: [propext, Quot.sound]
```

### deBits_ne_zero
Nonempty canonical representation decodes to nonzero.

```text
2026-12-09T18:10:17.082760173Z P04_TYPE_DEPS ATK.SATemNP.deBits_ne_zero: List,Bool,Ne,List.nil,ATK.SATemNP.Canonica,Nat,ATK.SATemNP.deBits,OfNat.ofNat,instOfNatNat
2026-12-09T18:10:17.082979493Z P04_BODY_DEPS ATK.SATemNP.deBits_ne_zero: List,Bool,Ne,List.nil,ATK.SATemNP.Canonica,List.rec,Nat,ATK.SATemNP.deBits,OfNat.ofNat,instOfNatNat,absurd,Eq,rfl,List.cons,Or.casesOn,Option,List.getLast?,Option.some,Bool.true,of_eq_true,Not,Eq.trans,False,True,congrArg,eq_false',False.elim,noConfusion_of_Nat,List.ctorIdx,not_false_eq_true,id,List.casesOn,Nat.bit,Eq.ndrec,HAdd.hAdd,instHAdd,instAddNat,HMul.hMul,instHMul,instMulNat,congrFun',cond,ite,instDecidableEqBool,Bool.cond_eq_ite,ite_eq_left_of_eq_true,eq_self,And,Nat.add_eq_zero_iff._simp_1,Zero.toOfNat0,MulZeroClass.toZero,Nat.instMulZeroClass,congr,MulZeroClass.toMul,Or,mul_eq_zero._simp_1,IsStrictOrderedRing.noZeroDivisors,Nat.instSemiring,Nat.instLinearOrder,Nat.instIsStrictOrderedRing,StarOrderedRing.toExistsAddOfLE,Nat.instNonUnitalSemiring,Nat.instPartialOrder,Nat.instStarRing,Nat.instStarOrderedRing,OfNat.ofNat_ne_zero._simp_1,Nat.instAddMonoidWithOne,Nat.instCharZero,Nat.instAtLeastTwoHAddOfNat,Nat.instNeZeroSucc,false_or,one_ne_zero._simp_1,Nat.instOne,and_false,Eq.symm,Eq.mp,Option.some.injEq,Or.inr,List.getLast?_cons_cons,Bool.casesOn,Bool.false,Eq.mpr,ite_eq_right_of_eq_false,Bool.false_eq_true,Eq.refl
2026-12-09T18:10:17.082094594Z 'ATK.SATemNP.deBits_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Marker: 2026-12-09T18:10:17.289719914Z P04_GROUP02_EXTRACTED

## Group 3
Deployment: 2f689079-83c9-428c-90f6-0be19621447d

Source commit: aadae5970154c9efd21399542a599b238ca5081f

### Lit
Boolean literal type.

```text
2026-12-09T18:59:48.844677689Z P04_TYPE_DEPS ATK.CookLevinTableau.Lit: 
2026-12-09T18:59:48.844678699Z P04_BODY_DEPS ATK.CookLevinTableau.Lit: Prod,ATK.CookLevinTableau.Var,Bool
2026-12-09T18:59:48.844677039Z 'ATK.CookLevinTableau.Lit' does not depend on any axioms
```

### Cla
Clause type.

```text
2026-12-09T18:59:48.844688579Z P04_TYPE_DEPS ATK.CookLevinTableau.Cla: 
2026-12-09T18:59:48.844689069Z P04_BODY_DEPS ATK.CookLevinTableau.Cla: List,ATK.CookLevinTableau.Lit
2026-12-09T18:59:48.844680059Z 'ATK.CookLevinTableau.Cla' does not depend on any axioms
```

### Sat
CNF satisfaction predicate.

```text
2026-12-09T18:59:48.844691329Z P04_TYPE_DEPS ATK.CookLevinTableau.Sat: ATK.CookLevinTableau.Var,Bool,List,ATK.CookLevinTableau.Cla
2026-12-09T18:59:48.844692499Z P04_BODY_DEPS ATK.CookLevinTableau.Sat: ATK.CookLevinTableau.Var,Bool,List,ATK.CookLevinTableau.Cla,Membership.mem,List.instMembership,Exists,ATK.CookLevinTableau.Lit,And,Eq,Prod.fst,Prod.snd
2026-12-09T18:59:48.844690279Z 'ATK.CookLevinTableau.Sat' does not depend on any axioms
```

### sat_append
Satisfaction of concatenation iff both parts satisfied.

```text
2026-12-09T18:59:48.844715079Z P04_TYPE_DEPS ATK.CookLevinTableau.sat_append: ATK.CookLevinTableau.Var,Bool,List,ATK.CookLevinTableau.Cla,Iff,ATK.CookLevinTableau.Sat,HAppend.hAppend,instHAppendOfAppend,List.instAppend,And
2026-12-09T18:59:48.844716159Z P04_BODY_DEPS ATK.CookLevinTableau.sat_append: ATK.CookLevinTableau.Var,Bool,List,ATK.CookLevinTableau.Cla,Eq.mpr,Iff,ATK.CookLevinTableau.Sat,HAppend.hAppend,instHAppendOfAppend,List.instAppend,And,Or,Membership.mem,List.instMembership,Exists,ATK.CookLevinTableau.Lit,Eq,Prod.fst,Prod.snd,id,congrFun',congrArg,forall_congr,implies_congr,ATK.CookLevinTableau.sat_append._simp_1_2,Eq.refl,Iff.intro,And.intro,Or.inl,Or.inr,And.casesOn,Or.casesOn
2026-12-09T18:59:48.844704799Z 'ATK.CookLevinTableau.sat_append' depends on axioms: [propext, Quot.sound]
```

### sat_flatten
Satisfaction of flattened CNFs iff every component satisfied.

```text
2026-12-09T18:59:48.844750359Z P04_TYPE_DEPS ATK.CookLevinTableau.sat_flatten: ATK.CookLevinTableau.Var,Bool,List,ATK.CookLevinTableau.Cla,Iff,ATK.CookLevinTableau.Sat,List.flatten,Membership.mem,List.instMembership
2026-12-09T18:59:48.844751269Z P04_BODY_DEPS ATK.CookLevinTableau.sat_flatten: ATK.CookLevinTableau.Var,Bool,List,ATK.CookLevinTableau.Cla,Eq.mpr,Iff,ATK.CookLevinTableau.Sat,List.flatten,Membership.mem,List.instMembership,Exists,And,ATK.CookLevinTableau.Lit,Eq,Prod.fst,Prod.snd,id,congrFun',congrArg,forall_congr,implies_congr,ATK.CookLevinTableau.sat_flatten._simp_1_2,Eq.refl,Iff.intro,Exists.intro,And.intro,Exists.casesOn,And.casesOn
2026-12-09T18:59:48.844749259Z 'ATK.CookLevinTableau.sat_flatten' depends on axioms: [propext, Quot.sound]
```

Marker: 2026-12-09T18:59:49.134483889Z P04_GROUP03_EXTRACTED
