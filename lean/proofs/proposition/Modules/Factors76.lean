import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor226
def F : Digits := (encodedSized 4 2 21 0x1808512a446)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 3 F 0 R0 := rootStep 3 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem u1 : PowerClaim 3 F R0 1 R0 := powOneStep 3 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 3 F R0 2 r1_2 := by
  exact mulStep 3 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
theorem p1_3 : PowerClaim 3 F R0 3 R1 := by
  exact mulStep 3 F r1_2 R0 R1 (Digits.leaf []) R0 5 2 1 3 (by decide) p1_2 u1 (by decide)
theorem frob1 : FrobClaim 3 F 1 R1 :=
  powerStepAt 3 F R0 R1 0 1 (by decide) frob0 p1_3
def R2 : Digits := (encodedSized 2 1 10 0x200)
theorem u2 : PowerClaim 3 F R1 1 R1 := powOneStep 3 _ _
def r2_2 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p2_2 : PowerClaim 3 F R1 2 r2_2 := by
  exact mulStep 3 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
theorem p2_3 : PowerClaim 3 F R1 3 R2 := by
  exact mulStep 3 F r2_2 R1 R2 (Digits.leaf []) R1 5 2 1 3 (by decide) p2_2 u2 (by decide)
theorem frob2 : FrobClaim 3 F 2 R2 :=
  powerStepAt 3 F R1 R2 1 2 (by decide) frob1 p2_3
def R3 : Digits := (encodedSized 4 2 20 0xa828a624a0)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 2 2 19 0x40000)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf []) R2 5 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf [0, 0, 2, 1, 1, 1, 1, 1]) R2 5 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 2 20 0xa049286650)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 2 20 0xa040904aaa)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 2 19 0x1081455846) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 19 0x1221199a80) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 2 20 0x6416a96104)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 2 20 0x6602a42825)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 2 19 0x11642a2899) R4 6 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 2 19 0x2a9916a944) R4 6 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 2 19 0x2690586aa4)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 2 20 0x9194a82464)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 2 19 0x1a149a2924) R5 6 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 2 19 0x26609245a4) R5 6 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 2 19 0x2292605886)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 2 20 0x92a5492a94)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 2 17 0x1aa6a9094) R6 6 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 2 18 0x660a02822) R6 6 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 2 19 0x22114a2946)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 2 19 0x11a5990982)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 2 17 0x149442021) R7 6 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 2 17 0x281a42001) R7 6 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 2 18 0x685909a49)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 2 19 0x296021aa65)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 2 17 0x142005850) R8 6 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 2 17 0x1a902a226) R8 6 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 2 20 0x46098a1645)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 2 19 0x119a492a40)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 1 15 0x19048246) R9 6 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 1 16 0x4110a429) R9 6 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 2 20 0x668190a46a)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 2 18 0x9a84a8a11)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 2 19 0x1465894a94) R10 6 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 2 17 0x21a459109) R10 6 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 2 20 0xa094021a24)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 2 18 0x94221498a)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 2 19 0x1a61198155) R11 6 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 2 17 0x246622896) R11 6 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 2 19 0x2aa1054284)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 2 20 0x6242264544)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 2 19 0x11446aa504) R12 6 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 2 19 0x284248a204) R12 6 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 2 17 0x269a04a68)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 2 19 0x19086654a5)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 2 17 0x104890909) R13 6 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 2 17 0x292a142a4) R13 6 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 2 20 0x560a2a2109)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 2 20 0xaa51a9a995)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 1 13 0x1aa1129) R14 6 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 1 16 0x59029185) R14 6 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 2 18 0x485115560)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 2 20 0x5280244946)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 2 19 0x1024686685) R15 6 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 2 19 0x1252990129) R15 6 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 2 20 0x9055a20418)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 2 18 0x885289496)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 1 15 0x16a98592) R16 6 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 1 15 0x2a8a6968) R16 6 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 2 20 0x515502848a)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 2 20 0xa201215880)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 2 19 0x1819220220) R17 6 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 2 19 0x1464419696) R17 6 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 2 20 0x862a41a816)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 2 18 0x841125289)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 2 19 0x11128552a0) R18 6 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 2 17 0x26944a254) R18 6 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (Digits.leaf [0, 1])
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 2 20 0xa259501540)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 2 19 0x1661a61526) R19 6 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 2 19 0x19a8502094) R19 6 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 2 20 0x864910a151) (Digits.leaf [1, 2, 2]) (encoded 4 2 0x800411a5025) (encoded 2 2 0x40000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 2 17 0x21088aaa2) (encoded 4 0 0xa01) (encoded 4 2 0x2418005900401) (Digits.leaf [0, 1, 0, 1]) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 3 F 4 := by
  refine ⟨coprimeStep 3 4 F R4 (encodedSized 4 2 20 0xa049286658) (encodedSized 4 2 20 0xa425299864) (encoded 4 2 0x1099681465) (encoded 2 3 0x440000007) (encoded 8 3 0x5200240a88b8846414ca801241000) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 3 F 5 := by
  refine ⟨coprimeStep 3 5 F R5 (encodedSized 4 2 20 0x6416a96100) (encodedSized 4 2 20 0x8a5a198662) (encoded 4 2 0x216816a195) (encoded 4 3 0x400000000501ad595) (encoded 8 3 0x12416d28e368a490001200000000) frob5 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 3 F 10 := by
  refine ⟨coprimeStep 3 10 F R10 (encodedSized 4 2 20 0x46098a1641) (encodedSized 4 2 20 0xa12a2589a1) (encoded 4 2 0x2465148150) (encoded 4 3 0x4080000000000000000) (encoded 8 3 0x4014916928a274e2a280a288000) frob10 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 20 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 20 (by decide) (by decide) (by decide) R20 frob20 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 10 at hle
  change d ∣ 20 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he10 : d = 10
  · subst d; exact coprime10
  interval_cases d <;> norm_num at *
end Factor226

namespace Factor227
def F : Digits := (encodedSized 4 4 66 0x4946a4248a59460a11555a2a509559411)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 3 F 0 R0 := rootStep 3 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem u1 : PowerClaim 3 F R0 1 R0 := powOneStep 3 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 3 F R0 2 r1_2 := by
  exact mulStep 3 F R0 R0 r1_2 (Digits.leaf []) R0 7 1 1 2 (by decide) u1 u1 (by decide)
theorem p1_3 : PowerClaim 3 F R0 3 R1 := by
  exact mulStep 3 F r1_2 R0 R1 (Digits.leaf []) R0 7 2 1 3 (by decide) p1_2 u1 (by decide)
theorem frob1 : FrobClaim 3 F 1 R1 :=
  powerStepAt 3 F R0 R1 0 1 (by decide) frob0 p1_3
def R2 : Digits := (encodedSized 2 1 10 0x200)
theorem u2 : PowerClaim 3 F R1 1 R1 := powOneStep 3 _ _
def r2_2 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p2_2 : PowerClaim 3 F R1 2 r2_2 := by
  exact mulStep 3 F R1 R1 r2_2 (Digits.leaf []) R1 7 1 1 2 (by decide) u2 u2 (by decide)
theorem p2_3 : PowerClaim 3 F R1 3 R2 := by
  exact mulStep 3 F r2_2 R1 R2 (Digits.leaf []) R1 7 2 1 3 (by decide) p2_2 u2 (by decide)
theorem frob2 : FrobClaim 3 F 2 R2 :=
  powerStepAt 3 F R1 R2 1 2 (by decide) frob1 p2_3
def R3 : Digits := (encodedSized 2 2 28 0x8000000)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 2 2 19 0x40000)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf []) R2 7 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf []) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 4 65 0x244a40942941916a88121911062599118)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 2 3 55 0x40000000000000)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (Digits.leaf []) R3 7 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 17 0x1186114a4) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 4 65 0x1462a590502540624148a059914625959)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 3 63 0x2a020464058291a19600206524615604)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 3 64 0x598a118429a50952185254a8262a9598) R4 8 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 3 62 0x44a1906668a0a1858a901a041a808a6) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 4 65 0x121902604855a2a2221290569488a8084)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 4 65 0x28a9242a60018a61492698a9441114945)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 3 64 0x688425015266199a94250a118a829080) R5 8 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 3 64 0x948a108290a5a490054a69a91a8808a9) R5 8 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 3 64 0x526015221195a05188918a5aa5642421)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 4 65 0x25a09954019409941814086416542a6a9)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 3 64 0x4a59465812a49a215612110915018206) R6 8 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 3 64 0x94561965926548421641aaa815919216) R6 8 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 3 63 0x1466456a828652826108242a00a29550)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 3 64 0x44985211814112a6619661a554082606)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 3 62 0x6a980144090811416a490816699546a) R7 7 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 3 62 0x5814a1222aa081a26516521012a9016) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 4 65 0x294000808012246549a8614019609aa92)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 3 64 0x6815062120800065a8526204a6582502)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 3 60 0x68a092404881515458696a16802121) R8 7 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 3 61 0x12a9918950a819aa085112524640801) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 4 65 0x1a1169902242826a02250818499411229)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 4 65 0x284506610949815a56548680900868018)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 3 64 0x6088106282198248aa918a42a2061565) R9 8 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 3 64 0x65949a9615410588949618190244a61a) R9 8 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 4 65 0x20411091a520610516295820294226984)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 4 65 0x20aa024119014a98429a52890a225005a)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 3 64 0x5266448201a495a88966a545126644aa) R10 8 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 3 64 0x919a058628810820981a94a18150181a) R10 8 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 3 64 0x89214690450864900812056896894160)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 3 63 0x2202916a099828089910aa26a519a156)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 3 64 0x4420a86956255556929541621a85a529) R11 8 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 3 62 0x49511184828448062481016420122a8) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 4 65 0x1498941290090a49081a58151820a9089)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 3 63 0x169441a0649109510616244066492566)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 3 62 0x4001004a0a008941181a1a9a9018809) R12 7 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 3 61 0x2a6484a02a422556965699866416a66) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 4 65 0x1169088561859a8a1604522649a951a04)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 3 64 0x486665a4542424468858461856a59856)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 3 64 0x6a99095642008628080149829868a912) R13 8 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 3 63 0x14406566a4289996aa26408a14641116) R13 8 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 3 64 0x8a0a9218650a690459a046a62150a084)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 4 65 0x19a596642949a80165225826220880a29)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 3 64 0x41520a6108486991425a942866818586) R14 8 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 3 64 0x60611a10048a18a81451296a46860820) R14 8 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 4 65 0x1a000614115616814220958665411914a)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 4 65 0x1816a85a504590485121012a1894a8164)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 3 62 0x410605158a45459889a645a86a55128) R15 7 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 3 63 0x25999298a50669945189146141014605) R15 8 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 3 62 0x90641a6606520556a58661218a96942)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 4 65 0x1006800620502a0181486090492581168)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 3 64 0x52986492949656021451822a25aa8011) R16 8 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 3 64 0x610860260461150104962056a0198955) R16 8 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 3 61 0x281989699a29800a8a0505599aa6106)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 4 65 0x282a852550520856402a1204a4a552114)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 3 58 0x58529a8a85022a89146aaa155aa99) R17 7 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 3 61 0x10aa410181a04469511610a24566995) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 4 65 0x1426651680808a5822069048116610084)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 3 64 0x645819a8214928a555682625802101aa)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 3 56 0x690905584804508650144659548a) R18 7 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 3 59 0x220229a5824601080605516651a1a9) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 4 65 0x116909a255828a85200a2586461404821)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 4 65 0x105551a064408a0491845422896aaaa55)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 3 64 0x690951a64495122421a2010156a4491a) R19 8 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 3 64 0x55244410606561212056006801909486) R19 8 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 4 65 0x2555611920556082069060945688a0584)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 3 64 0x82244186a8a6a18a0208966621a6a698)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 3 64 0x415206045909941586a48a0289a86825) R20 8 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 3 63 0x2180014926452011a01a144064201614) R20 8 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 3 63 0x21925862495989884406a69818255948)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 4 65 0x291141050a2991a505402188005598118)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 3 64 0x50941628544180a6449148266a916084) R21 8 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 3 64 0x4542249412a2604004a94a11542a45a4) R21 8 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 4 65 0x1a0986825689a5210406a09088aa54961)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 3 63 0x2656262028526a8211624aa009545989)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 3 60 0x49060084504625a8a0688808425126) R22 7 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 3 60 0x6610a002255224262a91a99944144a) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 4 65 0x144a1824281854a616101925a8208a208)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 4 65 0x146a21a0201962260a8866aa814642824)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 3 64 0x52a25969460485254861980908109a19) R23 8 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 3 64 0x4a9449968a64562a6506425114181928) R23 8 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 3 63 0x2200a41490991906188961910694a615)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 3 62 0xa5210449565086841426a9440465865)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 3 64 0x6846586149aa205201851a9aa124140a) R24 8 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 3 61 0x262455094108244999a904950082826) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 4 65 0x12818a8969a299618aa88995041180661)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 4 65 0x2a68904914168412629855066a81a9402)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 3 60 0x4220449022a428515121200412511a) R25 7 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 3 62 0x5022528081805a18946092a49a14429) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 4 65 0x1568a022859a92621410951a15692a155)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 4 65 0x21284840a128169298624585658404428)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 3 64 0x4888204862801a489258004988a90155) R26 8 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 3 64 0x8624a41225802a56596696a2a80a90a6) R26 8 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 4 65 0x216a4615110895189969860618091541a)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 4 65 0x1a68585968a9889455a1149a205411811)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 3 64 0x66858864a42a4a60a1046968818410a8) R27 8 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 3 64 0x428122829a5a0926214192582809902a) R27 8 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 4 65 0x212821a62112566191406024a59551815)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 4 65 0x1a804a0892a124999a82514401a5a1a04)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 3 64 0x486a5551845142818859480489109515) R28 8 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 3 64 0x9466480954096082a555aa4950160626) R28 8 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 3 64 0x66a28a861a021a1aa269a98519964498)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 4 65 0x291558595205896a25a4a1480a146a261)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 3 64 0x4a61a195050485a6521a24a656809998) R29 8 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 3 64 0x5a4a4009126008609a66246866045599) R29 8 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 4 65 0x200518120411942840851a0a621100801)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 4 65 0x150800294a0a00881a690998966689564)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 3 62 0x561029546694121281514a60a162868) R30 7 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 3 63 0x1245505654801a284692a94992419482) R30 8 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 4 65 0x2419048555505510516055aa562482191)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 4 65 0x1a4209854545101a58880816689009295)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 3 64 0x46219512a84a012856a016849a445aa8) R31 8 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 3 64 0x9116600286a592a0090a99645a052184) R31 8 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 4 65 0x255594115420914a25226a66a41260515)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 3 64 0x65595011898459125a42984901808646)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 3 64 0x5852919985266650969010162916a14a) R32 8 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 3 63 0x2808800211091999a849121924a66601) R32 8 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 3 64 0x42a0958918a946482618096a55899941)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 4 65 0x21888648449600680186a688102188169)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 3 64 0x50954a6a890500228826625894808150) R33 8 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 3 64 0x6a5186100406544680285aaa0248aa60) R33 8 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 4 65 0x14160454115062846914a028224418494)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 3 64 0x50049908a26500152811018492216818)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 3 62 0x444220a1559a66401616892a4605155) R34 7 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 3 62 0x561a0a8858521646880819a9a455604) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (encodedSized 4 4 65 0x2a49588168641a2a1692155605a199955)
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 4 65 0x1a5698a0982a201506528514a14886652)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 3 64 0x69520a8821065a10406a6658aa66a561) R35 8 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 3 64 0x4a6a5861946418a01404220222962226) R35 8 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
def R37 : Digits := (encodedSized 4 3 64 0x645145192551a2a9806a686a64869a92)
theorem u37 : PowerClaim 3 F R36 1 R36 := powOneStep 3 _ _
def r37_2 : Digits := (encodedSized 4 4 65 0x16482295269941696a59660a6412a4002)
theorem p37_2 : PowerClaim 3 F R36 2 r37_2 := by
  exact mulStep 3 F R36 R36 r37_2 (encodedSized 4 3 64 0x6514192515588622a66680a92a19159a) R36 8 1 1 2 (by decide) u37 u37 (by decide)
theorem p37_3 : PowerClaim 3 F R36 3 R37 := by
  exact mulStep 3 F r37_2 R36 R37 (encodedSized 4 3 64 0x969a68926a20285956a4609486188658) R36 8 2 1 3 (by decide) p37_2 u37 (by decide)
theorem frob37 : FrobClaim 3 F 37 R37 :=
  powerStepAt 3 F R36 R37 36 37 (by decide) frob36 p37_3
def R38 : Digits := (encodedSized 4 4 65 0x1985822419865499a55449118181a2a11)
theorem u38 : PowerClaim 3 F R37 1 R37 := powOneStep 3 _ _
def r38_2 : Digits := (encodedSized 4 3 64 0x8a51a18aa29a91229005944282881a85)
theorem p38_2 : PowerClaim 3 F R37 2 r38_2 := by
  exact mulStep 3 F R37 R37 r38_2 (encodedSized 4 3 62 0x55a80004a896059908256a256698058) R37 7 1 1 2 (by decide) u38 u38 (by decide)
theorem p38_3 : PowerClaim 3 F R37 3 R38 := by
  exact mulStep 3 F r38_2 R37 R38 (encodedSized 4 3 62 0x9224801a40845600101aa2548a9a9a9) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
theorem frob38 : FrobClaim 3 F 38 R38 :=
  powerStepAt 3 F R37 R38 37 38 (by decide) frob37 p38_3
def R39 : Digits := (encodedSized 4 3 64 0x8285a24050512498825062a148966400)
theorem u39 : PowerClaim 3 F R38 1 R38 := powOneStep 3 _ _
def r39_2 : Digits := (encodedSized 4 4 65 0x192918015509a82015085401a59629181)
theorem p39_2 : PowerClaim 3 F R38 2 r39_2 := by
  exact mulStep 3 F R38 R38 r39_2 (encodedSized 4 3 64 0x56881046a84a1a2aa1500240052a2260) R38 8 1 1 2 (by decide) u39 u39 (by decide)
theorem p39_3 : PowerClaim 3 F R38 3 R39 := by
  exact mulStep 3 F r39_2 R38 R39 (encodedSized 4 3 64 0x541a42410980a001022812525a921081) R38 8 2 1 3 (by decide) p39_2 u39 (by decide)
theorem frob39 : FrobClaim 3 F 39 R39 :=
  powerStepAt 3 F R38 R39 38 39 (by decide) frob38 p39_3
def R40 : Digits := (encodedSized 4 4 65 0x2291802a69955018aa04810a842a2145a)
theorem u40 : PowerClaim 3 F R39 1 R39 := powOneStep 3 _ _
def r40_2 : Digits := (encodedSized 4 4 65 0x2954168426016999168980a8226422025)
theorem p40_2 : PowerClaim 3 F R39 2 r40_2 := by
  exact mulStep 3 F R39 R39 r40_2 (encodedSized 4 3 62 0x458595a64481a15621265814826616a) R39 7 1 1 2 (by decide) u40 u40 (by decide)
theorem p40_3 : PowerClaim 3 F R39 3 R40 := by
  exact mulStep 3 F r40_2 R39 R40 (encodedSized 4 3 63 0x14255095a2a892496a98218a64061655) R39 8 2 1 3 (by decide) p40_2 u40 (by decide)
theorem frob40 : FrobClaim 3 F 40 R40 :=
  powerStepAt 3 F R39 R40 39 40 (by decide) frob39 p40_3
def R41 : Digits := (encodedSized 4 4 65 0x11054a6a2288006168240a66a2a25489a)
theorem u41 : PowerClaim 3 F R40 1 R40 := powOneStep 3 _ _
def r41_2 : Digits := (encodedSized 4 3 63 0x2aaa12226a9484486685222aa0860251)
theorem p41_2 : PowerClaim 3 F R40 2 r41_2 := by
  exact mulStep 3 F R40 R40 r41_2 (encodedSized 4 3 64 0x414a40982498a818581501560829a698) R40 8 1 1 2 (by decide) u41 u41 (by decide)
theorem p41_3 : PowerClaim 3 F R40 3 R41 := by
  exact mulStep 3 F r41_2 R40 R41 (encodedSized 4 3 62 0x501244882260609612490a545246a20) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
theorem frob41 : FrobClaim 3 F 41 R41 :=
  powerStepAt 3 F R40 R41 40 41 (by decide) frob40 p41_3
def R42 : Digits := (encodedSized 4 3 62 0x4140401045a2142986a891a58892058)
theorem u42 : PowerClaim 3 F R41 1 R41 := powOneStep 3 _ _
def r42_2 : Digits := (encodedSized 4 4 65 0x1188209988498249889586099821985a0)
theorem p42_2 : PowerClaim 3 F R41 2 r42_2 := by
  exact mulStep 3 F R41 R41 r42_2 (encodedSized 4 3 64 0x42194506051a9441a9625268565448a9) R41 8 1 1 2 (by decide) u42 u42 (by decide)
theorem p42_3 : PowerClaim 3 F R41 3 R42 := by
  exact mulStep 3 F r42_2 R41 R42 (encodedSized 4 3 64 0x41099480820120140294894282052604) R41 8 2 1 3 (by decide) p42_2 u42 (by decide)
theorem frob42 : FrobClaim 3 F 42 R42 :=
  powerStepAt 3 F R41 R42 41 42 (by decide) frob41 p42_3
def R43 : Digits := (encodedSized 4 3 64 0x6a520911869059658515a49914994112)
theorem u43 : PowerClaim 3 F R42 1 R42 := powOneStep 3 _ _
def r43_2 : Digits := (encodedSized 4 3 64 0x4a4490860591a820406565a410aa0628)
theorem p43_2 : PowerClaim 3 F R42 2 r43_2 := by
  exact mulStep 3 F R42 R42 r43_2 (encodedSized 4 3 58 0x45805086452908a669059941a6524) R42 7 1 1 2 (by decide) u43 u43 (by decide)
theorem p43_3 : PowerClaim 3 F R42 3 R43 := by
  exact mulStep 3 F r43_2 R42 R43 (encodedSized 4 3 60 0x425224188a11660945280550962921) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
theorem frob43 : FrobClaim 3 F 43 R43 :=
  powerStepAt 3 F R42 R43 42 43 (by decide) frob42 p43_3
def R44 : Digits := (encodedSized 4 4 65 0x1640955265611aaa86629116121221152)
theorem u44 : PowerClaim 3 F R43 1 R43 := powOneStep 3 _ _
def r44_2 : Digits := (encodedSized 4 3 64 0x6a6aa49a659484a911550a0952919451)
theorem p44_2 : PowerClaim 3 F R43 2 r44_2 := by
  exact mulStep 3 F R43 R43 r44_2 (encodedSized 4 3 62 0x50195a10602811aa90918820924a280) R43 7 1 1 2 (by decide) u44 u44 (by decide)
theorem p44_3 : PowerClaim 3 F R43 3 R44 := by
  exact mulStep 3 F r44_2 R43 R44 (encodedSized 4 3 62 0x50222048a024258026161199a1a0a60) R43 7 2 1 3 (by decide) p44_2 u44 (by decide)
theorem frob44 : FrobClaim 3 F 44 R44 :=
  powerStepAt 3 F R43 R44 43 44 (by decide) frob43 p44_3
def R45 : Digits := (encodedSized 4 4 65 0x142444a44656a81111a10419a94894418)
theorem u45 : PowerClaim 3 F R44 1 R44 := powOneStep 3 _ _
def r45_2 : Digits := (encodedSized 4 4 65 0x260a18a219194a8481655961116449202)
theorem p45_2 : PowerClaim 3 F R44 2 r45_2 := by
  exact mulStep 3 F R44 R44 r45_2 (encodedSized 4 3 64 0x610aa1904554250a2622508619a44962) R44 8 1 1 2 (by decide) u45 u45 (by decide)
theorem p45_3 : PowerClaim 3 F R44 3 R45 := by
  exact mulStep 3 F r45_2 R44 R45 (encodedSized 4 3 64 0x81252019982555610156960066559045) R44 8 2 1 3 (by decide) p45_2 u45 (by decide)
theorem frob45 : FrobClaim 3 F 45 R45 :=
  powerStepAt 3 F R44 R45 44 45 (by decide) frob44 p45_3
def R46 : Digits := (encodedSized 4 4 65 0x2a5029126aa91105a0518966024aa8585)
theorem u46 : PowerClaim 3 F R45 1 R45 := powOneStep 3 _ _
def r46_2 : Digits := (encodedSized 4 3 64 0xa0aa08689118aaa4419944a064126624)
theorem p46_2 : PowerClaim 3 F R45 2 r46_2 := by
  exact mulStep 3 F R45 R45 r46_2 (encodedSized 4 3 64 0x690489966550098a19545908aa2400a8) R45 8 1 1 2 (by decide) u46 u46 (by decide)
theorem p46_3 : PowerClaim 3 F R45 3 R46 := by
  exact mulStep 3 F r46_2 R45 R46 (encodedSized 4 3 63 0x25969249a0a50508126561668862814a) R45 8 2 1 3 (by decide) p46_2 u46 (by decide)
theorem frob46 : FrobClaim 3 F 46 R46 :=
  powerStepAt 3 F R45 R46 45 46 (by decide) frob45 p46_3
def R47 : Digits := (encodedSized 4 4 65 0x25441a1a528511a5644118212a2062955)
theorem u47 : PowerClaim 3 F R46 1 R46 := powOneStep 3 _ _
def r47_2 : Digits := (encodedSized 4 4 65 0x16a04188629182a011292516009a4a249)
theorem p47_2 : PowerClaim 3 F R46 2 r47_2 := by
  exact mulStep 3 F R46 R46 r47_2 (encodedSized 4 3 64 0x6542426881686095a804529810225410) R46 8 1 1 2 (by decide) u47 u47 (by decide)
theorem p47_3 : PowerClaim 3 F R46 3 R47 := by
  exact mulStep 3 F r47_2 R46 R47 (encodedSized 4 3 64 0x9515a828a56a0546004215909a02a018) R46 8 2 1 3 (by decide) p47_2 u47 (by decide)
theorem frob47 : FrobClaim 3 F 47 R47 :=
  powerStepAt 3 F R46 R47 46 47 (by decide) frob46 p47_3
def R48 : Digits := (encodedSized 4 4 65 0x20141461896640999648544a9a911a1a2)
theorem u48 : PowerClaim 3 F R47 1 R47 := powOneStep 3 _ _
def r48_2 : Digits := (encodedSized 4 3 64 0x5949295155999585a92095a490491869)
theorem p48_2 : PowerClaim 3 F R47 2 r48_2 := by
  exact mulStep 3 F R47 R47 r48_2 (encodedSized 4 3 64 0x50609554a080a6685952206a12520110) R47 8 1 1 2 (by decide) u48 u48 (by decide)
theorem p48_3 : PowerClaim 3 F R47 3 R48 := by
  exact mulStep 3 F r48_2 R47 R48 (encodedSized 4 3 63 0x22460844aa64404428209a4456989152) R47 8 2 1 3 (by decide) p48_2 u48 (by decide)
theorem frob48 : FrobClaim 3 F 48 R48 :=
  powerStepAt 3 F R47 R48 47 48 (by decide) frob47 p48_3
def R49 : Digits := (encodedSized 4 3 64 0xa291449295204950821898295a2a6259)
theorem u49 : PowerClaim 3 F R48 1 R48 := powOneStep 3 _ _
def r49_2 : Digits := (encodedSized 4 4 65 0x229a652915185064850562424a0a25489)
theorem p49_2 : PowerClaim 3 F R48 2 r49_2 := by
  exact mulStep 3 F R48 R48 r49_2 (encodedSized 4 3 64 0x466096061218496a11105098100028a4) R48 8 1 1 2 (by decide) u49 u49 (by decide)
theorem p49_3 : PowerClaim 3 F R48 3 R49 := by
  exact mulStep 3 F r49_2 R48 R49 (encodedSized 4 3 64 0x489850a96a6461282149a81408564049) R48 8 2 1 3 (by decide) p49_2 u49 (by decide)
theorem frob49 : FrobClaim 3 F 49 R49 :=
  powerStepAt 3 F R48 R49 48 49 (by decide) frob48 p49_3
def R50 : Digits := (encodedSized 4 4 65 0x11560500a80661a09155929954851a9aa)
theorem u50 : PowerClaim 3 F R49 1 R49 := powOneStep 3 _ _
def r50_2 : Digits := (encodedSized 4 3 64 0x92095a5a6411585a6562868998688180)
theorem p50_2 : PowerClaim 3 F R49 2 r50_2 := by
  exact mulStep 3 F R49 R49 r50_2 (encodedSized 4 3 62 0x68299a8846848015444696622915025) R49 7 1 1 2 (by decide) u50 u50 (by decide)
theorem p50_3 : PowerClaim 3 F R49 3 R50 := by
  exact mulStep 3 F r50_2 R49 R50 (encodedSized 4 3 62 0x4126254648469000564a6a96a021985) R49 7 2 1 3 (by decide) p50_2 u50 (by decide)
theorem frob50 : FrobClaim 3 F 50 R50 :=
  powerStepAt 3 F R49 R50 49 50 (by decide) frob49 p50_3
def R51 : Digits := (encodedSized 4 4 65 0x28451a9802896191aaa10009698a11a58)
theorem u51 : PowerClaim 3 F R50 1 R50 := powOneStep 3 _ _
def r51_2 : Digits := (encodedSized 4 4 65 0x28a502920aa26884680108412981a1552)
theorem p51_2 : PowerClaim 3 F R50 2 r51_2 := by
  exact mulStep 3 F R50 R50 r51_2 (encodedSized 4 3 64 0x41a5891018006846a4505a804209144a) R50 8 1 1 2 (by decide) u51 u51 (by decide)
theorem p51_3 : PowerClaim 3 F R50 3 R51 := by
  exact mulStep 3 F r51_2 R50 R51 (encodedSized 4 3 64 0xa419599102a4a95414a159a690665699) R50 8 2 1 3 (by decide) p51_2 u51 (by decide)
theorem frob51 : FrobClaim 3 F 51 R51 :=
  powerStepAt 3 F R50 R51 50 51 (by decide) frob50 p51_3
def R52 : Digits := (encodedSized 4 4 65 0x16909598506806866886255166044a8a1)
theorem u52 : PowerClaim 3 F R51 1 R51 := powOneStep 3 _ _
def r52_2 : Digits := (encodedSized 4 4 65 0x201448240aa904682a9941aaaa8aaa402)
theorem p52_2 : PowerClaim 3 F R51 2 r52_2 := by
  exact mulStep 3 F R51 R51 r52_2 (encodedSized 4 3 64 0x6a2421548002891a5a41592909956641) R51 8 1 1 2 (by decide) u52 u52 (by decide)
theorem p52_3 : PowerClaim 3 F R51 3 R52 := by
  exact mulStep 3 F r52_2 R51 R52 (encodedSized 4 3 64 0x564402aa846a2a81251581020880a496) R51 8 2 1 3 (by decide) p52_2 u52 (by decide)
theorem frob52 : FrobClaim 3 F 52 R52 :=
  powerStepAt 3 F R51 R52 51 52 (by decide) frob51 p52_3
def R53 : Digits := (encodedSized 4 4 65 0x15126a685558a0995810a298416526620)
theorem u53 : PowerClaim 3 F R52 1 R52 := powOneStep 3 _ _
def r53_2 : Digits := (encodedSized 4 4 65 0x256962910010108428a6a882a22262586)
theorem p53_2 : PowerClaim 3 F R52 2 r53_2 := by
  exact mulStep 3 F R52 R52 r53_2 (encodedSized 4 3 64 0x606a12515882812a916552698156512a) R52 8 1 1 2 (by decide) u53 u53 (by decide)
theorem p53_3 : PowerClaim 3 F R52 3 R53 := by
  exact mulStep 3 F r53_2 R52 R53 (encodedSized 4 3 64 0x88109a519a951a529a5166260992a946) R52 8 2 1 3 (by decide) p53_2 u53 (by decide)
theorem frob53 : FrobClaim 3 F 53 R53 :=
  powerStepAt 3 F R52 R53 52 53 (by decide) frob52 p53_3
def R54 : Digits := (encodedSized 4 4 65 0x26460a00001508950514124122049a500)
theorem u54 : PowerClaim 3 F R53 1 R53 := powOneStep 3 _ _
def r54_2 : Digits := (encodedSized 4 4 65 0x246269496500129641652a522946669a5)
theorem p54_2 : PowerClaim 3 F R53 2 r54_2 := by
  exact mulStep 3 F R53 R53 r54_2 (encodedSized 4 3 64 0x6468129424845a8602048191826651aa) R53 8 1 1 2 (by decide) u54 u54 (by decide)
theorem p54_3 : PowerClaim 3 F R53 3 R54 := by
  exact mulStep 3 F r54_2 R53 R54 (encodedSized 4 3 64 0x88a1998545499062994a8409258894a0) R53 8 2 1 3 (by decide) p54_2 u54 (by decide)
theorem frob54 : FrobClaim 3 F 54 R54 :=
  powerStepAt 3 F R53 R54 53 54 (by decide) frob53 p54_3
def R55 : Digits := (encodedSized 4 3 61 0x1a1a6808454658a94a92866a601196a)
theorem u55 : PowerClaim 3 F R54 1 R54 := powOneStep 3 _ _
def r55_2 : Digits := (encodedSized 4 3 64 0x40848a855606558a4996a116a421a484)
theorem p55_2 : PowerClaim 3 F R54 2 r55_2 := by
  exact mulStep 3 F R54 R54 r55_2 (encodedSized 4 3 64 0x56a0610a058286a9824685aa5829a088) R54 8 1 1 2 (by decide) u55 u55 (by decide)
theorem p55_3 : PowerClaim 3 F R54 3 R55 := by
  exact mulStep 3 F r55_2 R54 R55 (encodedSized 4 3 63 0x2525024416055095919499a2a9806245) R54 8 2 1 3 (by decide) p55_2 u55 (by decide)
theorem frob55 : FrobClaim 3 F 55 R55 :=
  powerStepAt 3 F R54 R55 54 55 (by decide) frob54 p55_3
def R56 : Digits := (encodedSized 4 3 64 0x49154a0160198424559426812580a89a)
theorem u56 : PowerClaim 3 F R55 1 R55 := powOneStep 3 _ _
def r56_2 : Digits := (encodedSized 4 4 65 0x129191814668408208898626400961065)
theorem p56_2 : PowerClaim 3 F R55 2 r56_2 := by
  exact mulStep 3 F R55 R55 r56_2 (encodedSized 4 3 56 0x5248840960082840205296801254) R55 7 1 1 2 (by decide) u56 u56 (by decide)
theorem p56_3 : PowerClaim 3 F R55 3 R56 := by
  exact mulStep 3 F r56_2 R55 R56 (encodedSized 4 3 60 0x6922a6a65681064091645aa0a90198) R55 7 2 1 3 (by decide) p56_2 u56 (by decide)
theorem frob56 : FrobClaim 3 F 56 R56 :=
  powerStepAt 3 F R55 R56 55 56 (by decide) frob55 p56_3
def R57 : Digits := (encodedSized 4 4 65 0x128920955811442aa1651a00285a6a501)
theorem u57 : PowerClaim 3 F R56 1 R56 := powOneStep 3 _ _
def r57_2 : Digits := (encodedSized 4 3 63 0x1a04691a1488085a1188118989858895)
theorem p57_2 : PowerClaim 3 F R56 2 r57_2 := by
  exact mulStep 3 F R56 R56 r57_2 (encodedSized 4 3 62 0x49a4682565111112511466a09a22614) R56 7 1 1 2 (by decide) u57 u57 (by decide)
theorem p57_3 : PowerClaim 3 F R56 3 R57 := by
  exact mulStep 3 F r57_2 R56 R57 (encodedSized 4 3 61 0x1a2286a59248169a065082142810295) R56 7 2 1 3 (by decide) p57_2 u57 (by decide)
theorem frob57 : FrobClaim 3 F 57 R57 :=
  powerStepAt 3 F R56 R57 56 57 (by decide) frob56 p57_3
def R58 : Digits := (encodedSized 4 4 65 0x19942a128a449882a92a1911041651555)
theorem u58 : PowerClaim 3 F R57 1 R57 := powOneStep 3 _ _
def r58_2 : Digits := (encodedSized 4 3 64 0x40a80264801608a58259012228842918)
theorem p58_2 : PowerClaim 3 F R57 2 r58_2 := by
  exact mulStep 3 F R57 R57 r58_2 (encodedSized 4 3 64 0x489a80104285a5151114aa1004820095) R57 8 1 1 2 (by decide) u58 u58 (by decide)
theorem p58_3 : PowerClaim 3 F R57 3 R58 := by
  exact mulStep 3 F r58_2 R57 R58 (encodedSized 4 3 63 0x105821a0629a9685640899094a69a256) R57 8 2 1 3 (by decide) p58_2 u58 (by decide)
theorem frob58 : FrobClaim 3 F 58 R58 :=
  powerStepAt 3 F R57 R58 57 58 (by decide) frob57 p58_3
def R59 : Digits := (encodedSized 4 3 64 0x696a5145899269089681a0284102a91a)
theorem u59 : PowerClaim 3 F R58 1 R58 := powOneStep 3 _ _
def r59_2 : Digits := (encodedSized 4 3 61 0x1a2165a105411146828824210008196)
theorem p59_2 : PowerClaim 3 F R58 2 r59_2 := by
  exact mulStep 3 F R58 R58 r59_2 (encodedSized 4 3 64 0x56552a99540052a85496106648868146) R58 8 1 1 2 (by decide) u59 u59 (by decide)
theorem p59_3 : PowerClaim 3 F R58 3 R59 := by
  exact mulStep 3 F r59_2 R58 R59 (encodedSized 4 3 60 0x5a1a66180a862558684a81a5455084) R58 7 2 1 3 (by decide) p59_2 u59 (by decide)
theorem frob59 : FrobClaim 3 F 59 R59 :=
  powerStepAt 3 F R58 R59 58 59 (by decide) frob58 p59_3
def R60 : Digits := (encodedSized 4 3 64 0x999065068288024141a9a94509912259)
theorem u60 : PowerClaim 3 F R59 1 R59 := powOneStep 3 _ _
def r60_2 : Digits := (encodedSized 4 3 64 0x8a4aa245a155a4129204159562010a49)
theorem p60_2 : PowerClaim 3 F R59 2 r60_2 := by
  exact mulStep 3 F R59 R59 r60_2 (encodedSized 4 3 62 0x518958998898852592422682691a520) R59 7 1 1 2 (by decide) u60 u60 (by decide)
theorem p60_3 : PowerClaim 3 F R59 3 R60 := by
  exact mulStep 3 F r60_2 R59 R60 (encodedSized 4 3 62 0x995a40a9916a285a691809a56908685) R59 7 2 1 3 (by decide) p60_2 u60 (by decide)
theorem frob60 : FrobClaim 3 F 60 R60 :=
  powerStepAt 3 F R59 R60 59 60 (by decide) frob59 p60_3
def R61 : Digits := (encodedSized 4 4 65 0x2414942555601055261a52291581a9149)
theorem u61 : PowerClaim 3 F R60 1 R60 := powOneStep 3 _ _
def r61_2 : Digits := (encodedSized 4 4 65 0x16a0066a48a1206812125a2a985a69a06)
theorem p61_2 : PowerClaim 3 F R60 2 r61_2 := by
  exact mulStep 3 F R60 R60 r61_2 (encodedSized 4 3 62 0x564a0a5856165406969a21560668012) R60 7 1 1 2 (by decide) u61 u61 (by decide)
theorem p61_3 : PowerClaim 3 F R60 3 R61 := by
  exact mulStep 3 F r61_2 R60 R61 (encodedSized 4 3 63 0x206169408a8898a9610484a692554881) R60 8 2 1 3 (by decide) p61_2 u61 (by decide)
theorem frob61 : FrobClaim 3 F 61 R61 :=
  powerStepAt 3 F R60 R61 60 61 (by decide) frob60 p61_3
def R62 : Digits := (encodedSized 4 4 65 0x10549210a00584896664042a1902019aa)
theorem u62 : PowerClaim 3 F R61 1 R61 := powOneStep 3 _ _
def r62_2 : Digits := (encodedSized 4 4 65 0x140928614004551a848a1504a11449a85)
theorem p62_2 : PowerClaim 3 F R61 2 r62_2 := by
  exact mulStep 3 F R61 R61 r62_2 (encodedSized 4 3 64 0x58419926009968a42212a1665601a810) R61 8 1 1 2 (by decide) u62 u62 (by decide)
theorem p62_3 : PowerClaim 3 F R61 3 R62 := by
  exact mulStep 3 F r62_2 R61 R62 (encodedSized 4 3 64 0x8194411858684a98201825a602209016) R61 8 2 1 3 (by decide) p62_2 u62 (by decide)
theorem frob62 : FrobClaim 3 F 62 R62 :=
  powerStepAt 3 F R61 R62 61 62 (by decide) frob61 p62_3
def R63 : Digits := (encodedSized 4 4 65 0x21124981540a824a2244229a006648541)
theorem u63 : PowerClaim 3 F R62 1 R62 := powOneStep 3 _ _
def r63_2 : Digits := (encodedSized 4 3 62 0x6908542182521082545001a12a29551)
theorem p63_2 : PowerClaim 3 F R62 2 r63_2 := by
  exact mulStep 3 F R62 R62 r63_2 (encodedSized 4 3 64 0x45a052681114a2966255646908285168) R62 8 1 1 2 (by decide) u63 u63 (by decide)
theorem p63_3 : PowerClaim 3 F R62 3 R63 := by
  exact mulStep 3 F r63_2 R62 R63 (encodedSized 4 3 61 0x18005585a22502280a0854012999809) R62 7 2 1 3 (by decide) p63_2 u63 (by decide)
theorem frob63 : FrobClaim 3 F 63 R63 :=
  powerStepAt 3 F R62 R63 62 63 (by decide) frob62 p63_3
def R64 : Digits := (encodedSized 4 4 65 0x192284251846958264a140868a5869868)
theorem u64 : PowerClaim 3 F R63 1 R63 := powOneStep 3 _ _
def r64_2 : Digits := (encodedSized 4 4 65 0x15a19a156858469a68594a42252291199)
theorem p64_2 : PowerClaim 3 F R63 2 r64_2 := by
  exact mulStep 3 F R63 R63 r64_2 (encodedSized 4 3 64 0x4a0800528849526182504241466a02a4) R63 8 1 1 2 (by decide) u64 u64 (by decide)
theorem p64_3 : PowerClaim 3 F R63 3 R64 := by
  exact mulStep 3 F r64_2 R63 R64 (encodedSized 4 3 64 0xaa59468826916aa1a4a685a222a99891) R63 8 2 1 3 (by decide) p64_2 u64 (by decide)
theorem frob64 : FrobClaim 3 F 64 R64 :=
  powerStepAt 3 F R63 R64 63 64 (by decide) frob63 p64_3
def R65 : Digits := (Digits.leaf [0, 1])
theorem u65 : PowerClaim 3 F R64 1 R64 := powOneStep 3 _ _
def r65_2 : Digits := (encodedSized 4 4 65 0x24462484486882024a465516aa4964158)
theorem p65_2 : PowerClaim 3 F R64 2 r65_2 := by
  exact mulStep 3 F R64 R64 r65_2 (encodedSized 4 3 64 0x5552082998914464aa4a980688a21504) R64 8 1 1 2 (by decide) u65 u65 (by decide)
theorem p65_3 : PowerClaim 3 F R64 3 R65 := by
  exact mulStep 3 F r65_2 R64 R65 (encodedSized 4 3 64 0xa2915a28050429541242149021444658) R64 8 2 1 3 (by decide) p65_2 u65 (by decide)
theorem frob65 : FrobClaim 3 F 65 R65 :=
  powerStepAt 3 F R64 R65 64 65 (by decide) frob64 p65_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 4 65 0x166660a6081088904105a112886682a92) (Digits.leaf [2, 1, 1]) (encoded 4 3 0x250108a58441911402624400050011) (encoded 2 3 0x206005000001007a) frob1 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 3 F 5 := by
  refine ⟨coprimeStep 3 5 F R5 (encodedSized 4 4 65 0x1462a590502540624148a059914625955) (encodedSized 4 4 65 0x11108a8a024a4868494682a4459108292) (encoded 4 3 0x5a192180a40600a95509468a0805aa29) (encoded 8 4 0x4944984a00201901384809220e0c91102f421630343552cac08d012dc0561074a402a0905111b240441251208000000) (encoded 8 4 0x600040000600080000400000000000000000022006600008082000010040200000008008000041011200) frob5 (by decide) (by decide)⟩
theorem coprime13 : FrobCoprime 3 F 13 := by
  refine ⟨coprimeStep 3 13 F R13 (encodedSized 4 4 65 0x1498941290090a49081a58151820a9085) (encodedSized 4 4 65 0x2249644090689581669a81a21a8a4aa6a) (encoded 4 3 0xa5200810244012a2569822459a5a6505) (encoded 8 4 0x410000002000580000000080020000202191080692200800000c0540400800400000401200001000000000000000000) (encoded 8 4 0x24000905200004924b50109025070010060140004482761a61501c02909402b2610180da24845828b2db523652448) frob13 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 65 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 65 (by decide) (by decide) (by decide) R65 frob65 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 32 at hle
  change d ∣ 65 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he13 : d = 13
  · subst d; exact coprime13
  interval_cases d <;> norm_num at *
end Factor227

namespace Factor228
def F : Digits := (encodedSized 8 4 96 0x21c41229b0599036e348450908a6c185388908a6c16648cc45b8d284845382248c509903)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 5 F 0 R0 := rootStep 5 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 5 F R0 1 R0 := powOneStep 5 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 5 F R0 2 r1_2 := by
  exact mulStep 5 F R0 R0 r1_2 (Digits.leaf []) R0 7 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 5 F R0 4 r1_4 := by
  exact mulStep 5 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 7 2 2 4 (by decide) p1_2 p1_2 (by decide)
theorem p1_5 : PowerClaim 5 F R0 5 R1 := by
  exact mulStep 5 F r1_4 R0 R1 (Digits.leaf []) R0 7 4 1 5 (by decide) p1_4 u1 (by decide)
theorem frob1 : FrobClaim 5 F 1 R1 :=
  powerStepAt 5 F R0 R1 0 1 (by decide) frob0 p1_5
def R2 : Digits := (encodedSized 2 2 26 0x2000000)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 7 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 2 2 21 0x100000)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf []) R1 7 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf []) R1 7 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 4 95 0x10a2936cb41a06186308b41c0982502002931014e000b0d92190896c88e084a4dc0a2291)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 2 3 51 0x4000000000000)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (Digits.leaf []) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 4 95 0x1089024228494540d82cc81c6948a44110dc6908a221460c6842d40e24808020504e4063)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (Digits.leaf [4, 2, 1, 2, 0, 1]) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 25 0x42c33110146a420128b) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 4 94 0x210499116414e368c26025401370341a8db7034dc86168b6c20642c962270961268c814)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 4 95 0x534c332148969140249104c8420442446445192e424462411a69309a25b6a12c840410a)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 4 94 0xb9086a128369c7249220a262430065190420285226324849c71348920320250a00870b) R3 8 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 4 94 0x186088148182140510c90e324c65005c1222c004246025340c0a48188cb463122819481)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 4 94 0xc42304b2533018024546504042e42218201180490d86638142a44e36c9060724648099) R3 8 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 4 93 0x26a48a48618c42e48e46546081212812d98198942c08c94592c851b24c48c6180c3844) R3 8 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 4 95 0x8968a29a2222e00114043204e32934428546594a402305849444c6a16838d49098d005b)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 4 95 0x832c165871b10c11c68b8813196db4040a08a43098220816426404a32ca6116642588d2)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 4 92 0x2d84888db48c48c0c281840c8c99134da8910d140182121352305a91c2d32a33126db) R4 8 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 4 95 0xe292410a24a6994a26a004b11911120b71184824b62045a1022604042116528ca9118a3)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 4 94 0x200da86008240b6800200992801004c989a4a150c4996098840126228430e230a31c69a) R4 8 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 4 93 0x284c8020098c852184c4e28c44a08615028c92c445480891370170a00964272225225b) R4 8 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 4 95 0xc801c05c4998588e14886c365070865c8c904b0d20594e404c51c6a4703292019910311)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 4 95 0x610202cc86050820b48b68a2d124202410021c65088181804489a8ca6a030a704519082)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 4 94 0x246518ca24405a51b50049b50448965b6810122137190538808e001344269370c2c250c) R5 8 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 4 94 0x1b6220900e361965c25c4097244c14108a04da4c07234a410444006049c20a01b893901)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 4 94 0xb0128dc2941182538db8c96134c34610498225040232c46a228960125984048468b801) R5 8 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 4 93 0x19210982e14106880504a32ca49b2536c42586c265a88148b69291c84211b8cb0a3654) R5 8 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 4 95 0x9232189c6926946a36400404d99128187220a43187130914094c93048dc25310c89188c)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 4 95 0x9290471a61909208224989a21445b88902129c68821412151011389930192465a621108)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 4 94 0x2184a4492132cb30224804c64a2037088192e044306004481a8e04a010b2026988a140a) R6 8 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 4 95 0xc08d30596e26636533205191118c291844b4c24c13183108d40446823216040c3804264)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 4 94 0x2310c2a04c30e04e40e080b4644a144b8a18e181b4d14c240029a8e460380982409a512) R6 8 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 4 94 0x236a488b81406430c9212412022084cc8100e34804937216532da45b302124212602450) R6 8 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 4 95 0x8961a8424044146996db0092488636503106c10a09012e040484348160b81b6980a0109)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 4 95 0x10b85481291c09351a30c7208db60260a30104b2d90a321260029b42484a7028926c92cc)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 4 94 0x230a48ca11a6220425120db8630537140c80220a412312489825b2590586e340c920264) R7 8 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 4 95 0x9b65351b8c182331008b8c30088c105b61c8630e19204418c949c6848626002c325c45c)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 4 94 0xb4034c449920921989169b25c2e34c92e024009c0d92988c240809a4596131186a4444) R7 8 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 4 94 0x209028da05945810272231b8e16d02616628dc2c98c921c8032130d3624649521101480) R7 8 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 4 95 0xe324a4db9206136820d081a84c6582086488636c98226a00d424851206120484964c61a)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 4 95 0x10349b31b31a8e265265c2db8e28c27226992180c86c120825169c51004821891025a05b)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 4 94 0x246606a491345b4da60042364391388a11930389b08250244930320b89905072324b8d9) R8 8 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 4 95 0x932532102da8e24d02486d18820db31045c32069a4d244146361b8d088c890043663101)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 4 94 0x82816029185032dc29485b0594616038cc6840dc0409112d02db30329c6d486011b309) R8 8 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 4 94 0x2170891a88869382130b31b2906485023044cb30808021c71a8cb90a84941432484808b) R8 8 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 4 95 0x5929b8412412a02924e128929009004a84160270c69089c6dc84445229a1196e3710293)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 4 95 0x9a0112c90194e009081b0a430a6c131a7094e48406c281924982441404a2e044c080212)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 4 94 0x2449b60a6d86a130b6140108183090d844c10065c09129a5233110a34948c989c102044) R9 8 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 4 95 0xa33122403238a401b41110a88c4d00e32d064320b4446d131b9184cc4089226d8212881)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 4 94 0x2201c8816090ca2e049a4c168966330b1038d030c8a350a64b6c49085030c82db651849) R9 8 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 4 94 0x86021027228d211084865c2894928494418830526824cb06046249b01a51169c8e3413) R9 8 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 4 95 0x842100cb90b2544004014812098880a16228042d281969368188410a40b11c85051c09a)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 4 95 0x10b2d88544882a34d420444c4028c12a23018c46da6504a300a6a10428190440a2421663)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 4 94 0x964b89388270c2e486464a89941a84170120a64972405b44c89a31049908a11c85070a) R10 8 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 4 95 0x5066460b04a00b3090e349468a60b6c10d931a4d04c42449108e38592e40d42d30a2298)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 4 94 0xb44412464045a30470c6a412165a71a6406620d080a85a84c4930e01128244c06c3053) R10 8 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 4 94 0x888020246231b40388c0896d03124186526a328070a4d360805004c81011c22424b491) R10 8 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 4 95 0x4c8818ca44361421109a0cc8022c36dc82228189168b04c5238cc08a90890c0c86a188b)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 4 95 0xe081489a81880c85151c45111a6e230268268b80a05430351010871069050c0098d048a)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 4 94 0x208c90184609248495192508db8a18226619120981132da31b81884450949871980a4d4) R11 8 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 4 95 0x8c8584c27133185120c33084936883218e028381b9244c169b70970482100264809a8d8)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 4 94 0x248487200d02810448494133110230d94589023022614dc0916a26da8c93201248612d3) R11 8 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 4 94 0x2288c6c480c8205122e20dc30b69b4940cb62464c68964a62328a52041050c0592da304) R11 8 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 4 95 0x406c284c0892534537212848d120368108a3248d404800446161c4c98188e18118134c9)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 4 94 0xa11349b6216d390061c6985248da12008b4c400322101b4e03040c081224c6c100928a)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 4 94 0xa2402ca8da8542e480208492286384a00231988271808b053049524109442283119404) R12 8 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 4 95 0x9231880c1232e242360368251305491a91089c28a24c69212251900345a0411218194a4)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 4 92 0x30a85800a21c04901c71880b5022512e32dc21a6d230c25c61911101961b700289500) R12 8 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 4 94 0x1431430322188161024002122011290c4600ca0a39026406880c080c6d4443608711902) R12 8 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 4 95 0xd484460826232271a29b5188618814412d889970129a8612cb8ca64188c66161c6db059)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 4 95 0xd18880e129012246146264030c08026365b90440902461901a32491061004c2d80102a0)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 4 94 0x849900a2d18d96d229a4cc6d90c925880830189c6d84c12803186d328a61102008490a) R13 8 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 4 95 0x10a3196514108c144288044491469a10b8a305c88245c89828c71349a4648e12444810d8)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 4 94 0x226639238028244d06214a205c21a22481c0a348112084432205c04b4d381960c312060) R13 8 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 4 94 0x211136598934122198104a066388808c28301a6948523122590084da31b8c220b492043) R13 8 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 4 93 0x485c6da68a09a0920528948c390388308491126331b85164330222070826484b2a204a)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 4 94 0x864911a0224621212184c985c61345088b02281c06069010142050888911186062208c)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 4 94 0x222e48622803082cb2486220405236dc8c16d00182c370251832092084b419660524044) R14 8 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 4 95 0x842cc2892cc88280c62401c45a24c29971a4cc25c4046e35024202612c98a16e020850b)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 4 92 0x21b0926e06da31b8444d126324b4e428221265b4248494a261845b48a65848a0a28e1) R14 8 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 4 94 0xc4c484b49c84928150961180c6908012036012842498a27131112082c965a31270809a) R14 8 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 4 95 0xcc0cc04285351020910c2d16c165341b2230982518d32999248838ca92281941a709482)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 4 95 0xe16804992034892626d20994894504238a36486db8024140213234596c424390c2c971a)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 4 90 0xa2a32c43015082a251a06008152302484908b4083010616cc24a08a24c64b88a014) R15 8 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 4 95 0x11125b02169111a8082586a18e385825c4dc88a0cb0cc0228034494e48506886034888e2)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 4 94 0x240d88140943130da09161945065b4510524106c14806cb4a00993097134db89131c88c) R15 8 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 4 92 0x31988c4c090850b44231a0cb2648016e26a411864b29b6d482001b2d02d806101b8c4) R15 8 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 4 95 0x9904321988161a40a0122e28492db24b89a21051181c92265165a41c0594024ca60a2c0)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 4 95 0xc40242e46590192cc2d071b12030a8e06c34238d24ca0c10644238a130a2cc92021a8c4)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 4 94 0x217192d092049340410261229111324910b4a410a8416496907238e16224d00228e2600) R16 8 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 4 95 0xa031804945141c8410816440c82905182c029100250c60a49a4215016016623082a4048)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 4 94 0x2051409390128c80925381342140212404c8ca6894cc9027032cc82172182422144c81a) R16 8 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 4 94 0xc8e34016905230082db4a206124989a81488108404120c85c6da44a0a401a71c29c0e0) R16 8 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 4 93 0x44d930a91084b80151c0444416a169c60c9118948909006da0886c982184a01a89c859)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 4 95 0x5965b0812e26c12d98424d98640536e36c844851890a10a2a39144c089131340991c29c)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 4 94 0x223090120ca2e26a064808c20c91271a00c89404c01c60b4da4a105b3248c04c26a4022) R17 8 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 4 95 0x4a2407009006c991c3013102e290921a8d168c31c4d80224d96d3681623661822323088)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 4 94 0x960c80369301844481084186121a7127100e090245032110a0644d312481970069120a) R17 8 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 4 94 0x1045c05228a84a4a04c890012265c8488cc89132089944109949c21084c60901b401523) R17 8 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 4 95 0x1042a340430904145c01970046372021c8a22520529235104144434046d8721850702820)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 4 93 0x12d24212d14612112d880205a8620e16808400084a280070101a4541138544148e34c4)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 4 90 0x911990980c4620594dc8a141a4d325069b09325144904a06128b20844c04828c314) R18 8 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 4 95 0xc91090818dc8609130530c86cb30c50362131312425146328341a8d1220504203843703)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 4 90 0xa8000a360b3046d902448991a48032184466469a0d82d100310a6cc4610db0ca681) R18 8 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 4 92 0x4218238e32e148370008350949000a02472369b4db4414200a185a9217014622c2641) R18 8 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 4 95 0xa48400510e18120db5104d410124c50c7201013047223024904c921b5136e412191264c)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 4 94 0x1b6db25321a09b50b8140c96c24c08436944981118648a421c68a65361220b684809840)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 4 94 0x891a3000824432622084114ca0c98032c32e001986492225b0484223208e271b222400) R19 8 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 4 95 0x11249941c8d18242006d091445c0a368420c2886c32036101194196108e38600a4223881)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 4 92 0x8c102282141284a6806614630818db0c92da20911984a89b6d2101402122094694683) R19 8 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 4 94 0xb2a188848c4e16144518e12e188a40b31384300130c2a30237005230106e344045488a) R19 8 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 4 94 0x130a26d30508626e165200b0996502044e308b29331c7092090c30da64370389a42401a)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 4 93 0x160c00c00a31c8930c44c160c70a84260b51b09b8e226285245168c8c92840030d3052)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 4 94 0x2110108171060024b0403000432e149266245b62485c9034e44114942ca0c03094ca493) R20 8 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 4 94 0x224590036034614422434dc2a26924198c19232d36d42184db6206882198204ca6592dc)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 4 90 0x92034946140d152440471c8c00d12cb21c01164425b8490186448a22c130a80c200) R20 8 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 4 93 0x311230860391220861c11c11b1244490a184491c2440ca8d84437208502d161920150b) R20 8 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 4 95 0x626d905448a64b6c20990d271b4240440198c389282081b8144022a0253509810643201)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 4 95 0x8a65c4816d861452324a6d864c0018000116e132111c4020198534244e126428c0c0250)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 4 92 0x8912a22116914d46cc68a81091b10466124324c68941a4131203240d10a00a2888883) R21 8 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 4 95 0x11c80024930a6209048e36918630992808d200b45a9226448584828022d472172144c4cc)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 4 94 0x244e18d38186646437148e42c14086e128488a85b08a91c1010c98d96d849368885185a) R21 8 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 4 93 0x36d284c6822524e30443188490421092da8e451332171b45c85c7111092500c071465c) R21 8 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 4 95 0x8a11821b2102646e450c2a04408912818d271025311b05a4c401c61b8216120c04c44a0)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 4 95 0x10940a50404001045391a0992404cc0128e16a22c260a4926d24e47200a14c42836524d0)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 4 94 0xb5216c90e260380071909c85129968291a4408cb2e140211140868c80c60b44085a2ca) R22 8 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 4 95 0x402c84240e00d42845008c22c46636d26216927198d80824988146538d061b2cc6a22c2)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 4 94 0xb21a86085324b8c441c10805a8990e36643112806834548a16d384181c8907082c9901) R22 8 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 4 94 0xc8c040870c8ca6121110636d820b8d265968c20189c8d96d06524a02e325b912484814) R22 8 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 4 95 0x5b05b81290c11a6db5141190231145012114d92114c04a16c328c8488004d90800538c3)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 4 95 0x500612544c26805112892410d02db4910cb1089123212818888014098a26d348145b2db)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 4 94 0x2444120126149b2c90d128045928b8022982e36d144849b8a28c490448a69a4e365a324) R23 8 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 4 93 0x38c004a3026e311c2d104446440404b4848238d409b72424328184b5234544e16e4408)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 4 94 0xc30b0142504c08c34110e15202190816428494e080c69b04b0232812d14234cc918623) R23 8 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 4 92 0x25c71c30b65490092244c22041160811b90c82249225b7132090910830a109b8a1804) R23 8 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 4 95 0x11061212110409200c0c34504d392110b4d344260250a90a21a48180b8e40d06dc32064c)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 4 95 0xc31149184940416803205214498c400c3236542e40182430528da25a419919459041423)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 4 94 0x94646189020412890d36836042db1102cb4602544546c84a30490008010826d985a412) R24 8 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 4 95 0x8810920281c6402e229040371411c68b4cb4c98890480c32c021151c2dc8a240b8408a2)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 4 94 0x203113122a38932dc24964c28326280c0a44222d82197042430d18534ca6239114db844) R24 8 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 4 94 0x1270285205c2dc82128272208269b4ca41081926189228424950171c60b0a2261612014) R24 8 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 4 95 0x4241a02484a25468b8a348c29c8814d440320c8214026d081026468b2c4083702421260)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 4 95 0x1100199235220d349365464b0039204194444c42d232471348810b1114434dc4a420c8e4)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 4 94 0x929c44a2146c46612d96c810a4d18d148c0c97083037108943132e01100e068110c61c) R25 8 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 4 95 0x5a04349b6048188a180461925c02489c6db2dc6dc40329960a8834634cb45170848b262)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 4 94 0x92cc2104113142d84d38996e201300281048244948a8107008dc5032824e24a229470b) R25 8 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 4 94 0x2451a60b44860c8412993010908a085a46344102062031c85c9226a01032044d1324219) R25 8 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 4 95 0x444604ca2c26e084a90428331a71a1210a44442d804b2518e24a28120d98d84624488d0)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 4 95 0xd18a426424c40381a8448048cc4d811372484a0e20e42494c92120826998137084c1091)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 4 94 0x822051a2814642828e30894091022c04c84504e03236490188918a36610024642d890b) R26 8 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 4 95 0x1122486e24d00d23032e120005b3143014841204e28d28140802a40920192448c2111722)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 4 94 0x226610dc5122414d12914649236219222db1084d00947020194e408848965045405a303) R26 8 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 4 94 0x2266068851b10c82041c8844e10dc90a8802196d140c29171c0932c90c46c28ca103010) R26 8 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 4 95 0x5232128985352345c10a0518cc6018140ca7223025090626db40b6932da9039210c445b)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 4 95 0x1192004d27024c851085066061432124b48a91c49970931a4018d92094c180960a002001)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 4 94 0x800c49a25951a64126371365a11c70809851c8192db25b1108004132839106c9303103) R27 8 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 4 95 0xcc2995100988488c400249c5228210509209020532c389044950c66405312331a4a40e0)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 4 94 0xc8d46035228426542d128990081b0c010150a6c911809211a4d08232126981148c96d2) R27 8 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 4 94 0x194508cc4224008806d366061411325970a01061282000c2c331a2980c00c24a00616a4) R27 8 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 4 94 0x100810424e38242e14922dc80b0221198206819248e386392245c0d24008cb65989a6e4)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 4 95 0x11282488c6a151461b28851c8228934d031c5016530628d12a04dc85b7180482d46c3324)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 4 94 0xc11b64311422106469040024c4a10002ca42451a81129288812290002065a2c2623098) R28 8 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 4 94 0x1c0242d050a50b4188a471905250a4414588e07094936d22e202021c11348329124a499)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 4 94 0x94dc40081949a4e391c6c95248244640c206004082289c2d168a8834092c4011322498) R28 8 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 4 93 0x30246812cb20011a6100d124162204464908048b08a6500181200c180305948348c28b) R28 8 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 4 95 0x9b61b25804c01930b8cc82391a4d80120d888289345a28991389105380a6c39116c230c)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 4 95 0x1106c42040c88486e27002cb05c68b2e40a424b8186147249232406946526d431471a881)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 4 92 0x81a65a0200e47186140212414c42d092284064264241a2d064a2884a32d26d990c260) R29 8 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 4 94 0xa6640d828a6a309c84081289b4606d98da0034486c08a21128628532934c90484c28c8)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 4 94 0x92906406588c44804c805489401c29c70b2c33230047092d02096883014d840309165a) R29 8 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 4 92 0x50441884248a24b21388184944849451369084321a00a2011180d24916d20c85222ca) R29 8 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (encodedSized 8 4 95 0x419144015148086da4c066129800891a0d90c82d890b24081321a1212d34142c26c32d1)
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 4 95 0x11a6c11029024c15192c18e488c4418488cc45a8e300892130c41229920851b484201649)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 4 94 0x228e18c94148a400b4d148b50a26404292289960389312051951a7212e12a04892d2920) R30 8 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 4 95 0x4b45c0c341381c00b81c0d291b8587024c912044a8148e390030b4d321c40c2a000465a)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 4 94 0xc41450a71a4d031a0c201c4416034d291171420051940b04c21c20445002068845841b) R30 8 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 4 94 0x102587006840e26108600518a22dc11971240a0d26e061c85c0a16124127122d94436a4) R30 8 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
def R32 : Digits := (encodedSized 8 4 95 0x11c05c6635124e021b7128908c288861811242029c4d00dc89985a90185460a654258809)
theorem u32 : PowerClaim 5 F R31 1 R31 := powOneStep 5 _ _
def r32_2 : Digits := (encodedSized 8 4 95 0x12408905b11209a0d901c0c451048b71a71001229168126388c0cb09b41410c8dc41285a)
theorem p32_2 : PowerClaim 5 F R31 2 r32_2 := by
  exact mulStep 5 F R31 R31 r32_2 (encodedSized 8 4 94 0x89042d380b92304a0c08901002218998d02c846230c0d04634596408e30c38a2700113) R31 8 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 8 4 94 0x1350080920010181188386188441029468908c0639194590d80010c11007088d2260640)
theorem p32_4 : PowerClaim 5 F R31 4 r32_4 := by
  exact mulStep 5 F r32_2 r32_2 r32_4 (encodedSized 8 4 94 0xa0942538ca81001064929100a61189c4804a404005805a6c950b8034428d031361b423) R31 8 2 2 4 (by decide) p32_2 p32_2 (by decide)
theorem p32_5 : PowerClaim 5 F R31 5 R32 := by
  exact mulStep 5 F r32_4 R31 R32 (encodedSized 8 4 93 0x26da32360a4634a48824c37246c088c90160469322250b8080e484080a50c2234e48db) R31 8 4 1 5 (by decide) p32_4 u32 (by decide)
theorem frob32 : FrobClaim 5 F 32 R32 :=
  powerStepAt 5 F R31 R32 31 32 (by decide) frob31 p32_5
def R33 : Digits := (encodedSized 8 4 95 0x11090965981a89b5235184986084500c88da7216908246528da4c401a8140a00920cb85c)
theorem u33 : PowerClaim 5 F R32 1 R32 := powOneStep 5 _ _
def r33_2 : Digits := (encodedSized 8 4 94 0x1831b6cc1146238603048426c46dc71a45c28b86305904b4d92d929389c9222926046d2)
theorem p33_2 : PowerClaim 5 F R32 2 r33_2 := by
  exact mulStep 5 F R32 R32 r33_2 (encodedSized 8 4 94 0xc6d14000630d492040208b81c1081214026e42a40026e12d30c111850c29390a111283) R32 8 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 8 4 95 0xca2c80d06020cb69c22349850a92065481c2e32d181b4d365a4e15142946214d45038c1)
theorem p33_4 : PowerClaim 5 F R32 4 r33_4 := by
  exact mulStep 5 F r33_2 r33_2 r33_4 (encodedSized 8 4 92 0x8238402c08214e06c948000081461864385a2e28018210e47210404884196642dc8c9) R32 8 2 2 4 (by decide) p33_2 p33_2 (by decide)
theorem p33_5 : PowerClaim 5 F R32 5 R33 := by
  exact mulStep 5 F r33_4 R32 R33 (encodedSized 8 4 94 0x134a28d18548508908910a48182944042210894224cb81b29424989a45a91c8c28c988c) R32 8 4 1 5 (by decide) p33_4 u33 (by decide)
theorem frob33 : FrobClaim 5 F 33 R33 :=
  powerStepAt 5 F R32 R33 32 33 (by decide) frob32 p33_5
def R34 : Digits := (encodedSized 8 4 94 0xa0982c48142646915214c448865b6906d024c2d370241b4486d98d22cc0420c0604922)
theorem u34 : PowerClaim 5 F R33 1 R33 := powOneStep 5 _ _
def r34_2 : Digits := (encodedSized 8 4 95 0xd430c8c46d480206264a0e184c81400441141408c86371812129c60391c4e38618802cc)
theorem p34_2 : PowerClaim 5 F R33 2 r34_2 := by
  exact mulStep 5 F R33 R33 r34_2 (encodedSized 8 4 94 0x922345a4c24c14d34c43246e32a492269910300b31861204a8a164b2d328b51201c84c) R33 8 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 8 4 95 0xe48946596c164291b8a30112dc12085b05c2a16db45c4028c08e392429409c46045c618)
theorem p34_4 : PowerClaim 5 F R33 4 r34_4 := by
  exact mulStep 5 F r34_2 r34_2 r34_4 (encodedSized 8 4 94 0x222022d981c3229016c86126432d20926a291244262329b42190b2042d12c1841053302) R33 8 2 2 4 (by decide) p34_2 p34_2 (by decide)
theorem p34_5 : PowerClaim 5 F R33 5 R34 := by
  exact mulStep 5 F r34_4 R33 R34 (encodedSized 8 4 94 0x1269848468322371b0080c26994104e251a8230418d22c12c37006915202090800a0289) R33 8 4 1 5 (by decide) p34_4 u34 (by decide)
theorem frob34 : FrobClaim 5 F 34 R34 :=
  powerStepAt 5 F R33 R34 33 34 (by decide) frob33 p34_5
def R35 : Digits := (encodedSized 8 4 95 0x584d16d311311a6408646a26a370b40926064402245441c29869c2104d90e380440388b)
theorem u35 : PowerClaim 5 F R34 1 R34 := powOneStep 5 _ _
def r35_2 : Digits := (encodedSized 8 4 95 0x512990623082030902418d84d00926ca5112c22584e242391a85466368228a020304522)
theorem p35_2 : PowerClaim 5 F R34 2 r35_2 := by
  exact mulStep 5 F R34 R34 r35_2 (encodedSized 8 4 92 0x30b64950c12108c0444826127226110880cb1129014246a37133020980d244448b724) R34 8 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 8 4 95 0xd83134400d22206e386005345a4206413218d271890810a8020cb2dc8e12da0d20d189c)
theorem p35_4 : PowerClaim 5 F R34 4 r35_4 := by
  exact mulStep 5 F r35_2 r35_2 r35_4 (encodedSized 8 4 94 0xc6110cb4218512a01204d92ca3116cb5038802d144312280b8d969a401853092259808) R34 8 2 2 4 (by decide) p35_2 p35_2 (by decide)
theorem p35_5 : PowerClaim 5 F R34 5 R35 := by
  exact mulStep 5 F r35_4 R34 R35 (encodedSized 8 4 93 0x389b8508cb11962084a7246040036d30948c18a14632db45b0438040638d488a411810) R34 8 4 1 5 (by decide) p35_4 u35 (by decide)
theorem frob35 : FrobClaim 5 F 35 R35 :=
  powerStepAt 5 F R34 R35 34 35 (by decide) frob34 p35_5
def R36 : Digits := (encodedSized 8 4 93 0x28d286425360148405080c22245a6428444e224c0e06628898006a401a0636822c3203)
theorem u36 : PowerClaim 5 F R35 1 R35 := powOneStep 5 _ _
def r36_2 : Digits := (encodedSized 8 4 95 0xe16a404168801a71c0c805991a12021b3228e06cb2019085205148d348148b209883289)
theorem p36_2 : PowerClaim 5 F R35 2 r36_2 := by
  exact mulStep 5 F R35 R35 r36_2 (encodedSized 8 4 94 0x92a080b2592d809a48c2884408210cb40a2432cc0538c285162351128c0144a08d0301) R35 8 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 8 4 95 0x6030889b41b69931a0994634a202291105245b4593028034d85242644d38612e260a4e3)
theorem p36_4 : PowerClaim 5 F R35 4 r36_4 := by
  exact mulStep 5 F r36_2 r36_2 r36_4 (encodedSized 8 4 94 0x240dc05c0936601226e481460b30c88c71889b40a22109490109b8c124066431a202449) R35 8 2 2 4 (by decide) p36_2 p36_2 (by decide)
theorem p36_5 : PowerClaim 5 F R35 5 R36 := by
  exact mulStep 5 F r36_4 R35 R36 (encodedSized 8 4 94 0xa8cb88c4a26002d37212d111372430100941231c3116c14c42d248489284006488a082) R35 8 4 1 5 (by decide) p36_4 u36 (by decide)
theorem frob36 : FrobClaim 5 F 36 R36 :=
  powerStepAt 5 F R35 R36 35 36 (by decide) frob35 p36_5
def R37 : Digits := (encodedSized 8 4 95 0x9232061b28c0218d20e240404029060930c48a8614146a330b85305b51b6c47190118c9)
theorem u37 : PowerClaim 5 F R36 1 R36 := powOneStep 5 _ _
def r37_2 : Digits := (encodedSized 8 4 95 0xc450a28c5046946da4082e171471b3142542887093143218434194836c909b09a6c2710)
theorem p37_2 : PowerClaim 5 F R36 2 r37_2 := by
  exact mulStep 5 F R36 R36 r37_2 (encodedSized 8 4 90 0x212dc24b2c26e04e191040c6442e131969470c05062470c4080d821250c45c84c8cb) R36 8 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 8 4 95 0x10b69b0898142410024d449a28a04c51404080030b3010d05044145033040d2210859011)
theorem p37_4 : PowerClaim 5 F R36 4 r37_4 := by
  exact mulStep 5 F r37_2 r37_2 r37_4 (encodedSized 8 4 94 0x204498d44d32c08002186a28016cb69c4246630e372442168b81a61350c4922d081b10b) R36 8 2 2 4 (by decide) p37_2 p37_2 (by decide)
theorem p37_5 : PowerClaim 5 F R36 5 R37 := by
  exact mulStep 5 F r37_4 R36 R37 (encodedSized 8 4 92 0x6db6088d365a2128c80401030db4d369031361290b6244584a141a91925a24b608484) R36 8 4 1 5 (by decide) p37_4 u37 (by decide)
theorem frob37 : FrobClaim 5 F 37 R37 :=
  powerStepAt 5 F R36 R37 36 37 (by decide) frob36 p37_5
def R38 : Digits := (encodedSized 8 4 95 0x1224144c450826360040251a51949b49090c20924929a5136016cc6c96d400800a524008)
theorem u38 : PowerClaim 5 F R37 1 R37 := powOneStep 5 _ _
def r38_2 : Digits := (encodedSized 8 4 95 0x11c46045b44025a45104831c51886031a6e028069b6d351048a24821060061b21a40a209)
theorem p38_2 : PowerClaim 5 F R37 2 r38_2 := by
  exact mulStep 5 F R37 R37 r38_2 (encodedSized 8 4 94 0x230a401305880b8a269a7044e100a20844b0dc8d94146098803248a00514e4480691110) R37 8 1 1 2 (by decide) u38 u38 (by decide)
def r38_4 : Digits := (encodedSized 8 4 94 0x92922a06539147208a30428504d12486c35134c449231461b90489845180008449a290)
theorem p38_4 : PowerClaim 5 F R37 4 r38_4 := by
  exact mulStep 5 F r38_2 r38_2 r38_4 (encodedSized 8 4 94 0xc72208c7004194cc04428a6126113092184d33106c471b1044e46001202c228901b282) R37 8 2 2 4 (by decide) p38_2 p38_2 (by decide)
theorem p38_5 : PowerClaim 5 F R37 5 R38 := by
  exact mulStep 5 F r38_4 R37 R38 (encodedSized 8 4 93 0x282022110b6cb8909138886938d060b88c30200869031268c4d44c020c8a32924214d0) R37 8 4 1 5 (by decide) p38_4 u38 (by decide)
theorem frob38 : FrobClaim 5 F 38 R38 :=
  powerStepAt 5 F R37 R38 37 38 (by decide) frob37 p38_5
def R39 : Digits := (encodedSized 8 4 95 0xe391a2448c34890c488351801304308320c7186c12594c36630008c361225025441c884)
theorem u39 : PowerClaim 5 F R38 1 R38 := powOneStep 5 _ _
def r39_2 : Digits := (encodedSized 8 4 95 0xa02934081103182521023092cc21810308060102204308a21c6d110c8626d068c0d9682)
theorem p39_2 : PowerClaim 5 F R38 2 r39_2 := by
  exact mulStep 5 F R38 R38 r39_2 (encodedSized 8 4 94 0xa89b01922390c4c06222e460c8a44da4146c809911b84185c28c400648251062441201) R38 8 1 1 2 (by decide) u39 u39 (by decide)
def r39_4 : Digits := (encodedSized 8 4 95 0xd82402544a34428826e32900a48d350b4606125122d410c65a0ca8c10040a26db20371c)
theorem p39_4 : PowerClaim 5 F R38 4 r39_4 := by
  exact mulStep 5 F r39_2 r39_2 r39_4 (encodedSized 8 4 94 0x218114099216dc06020c90329c2d17002036a24c380b5046cc70a01325c02071165c2e0) R38 8 2 2 4 (by decide) p39_2 p39_2 (by decide)
theorem p39_5 : PowerClaim 5 F R38 5 R39 := by
  exact mulStep 5 F r39_4 R38 R39 (encodedSized 8 4 94 0x1445b3038496888525032a06548e32c090a8988086d37010584d92d28902dc2db49c05a) R38 8 4 1 5 (by decide) p39_4 u39 (by decide)
theorem frob39 : FrobClaim 5 F 39 R39 :=
  powerStepAt 5 F R38 R39 38 39 (by decide) frob38 p39_5
def R40 : Digits := (encodedSized 8 4 95 0xca2c94c42c20448530d12420830898c324a21850a45401c10922288481460b2538502d1)
theorem u40 : PowerClaim 5 F R39 1 R39 := powOneStep 5 _ _
def r40_2 : Digits := (encodedSized 8 4 95 0x1033146640a12436a071481b0012045011135141020534424647234986dc6d1881808452)
theorem p40_2 : PowerClaim 5 F R39 2 r40_2 := by
  exact mulStep 5 F R39 R39 r40_2 (encodedSized 8 4 94 0x2440388849111428a68c4e210085a2a169460031a4e40a025370b91a45490181009864b) R39 8 1 1 2 (by decide) u40 u40 (by decide)
def r40_4 : Digits := (encodedSized 8 4 95 0x9b8422e444a2db50068172112281a31864251371b0c369a4124d99016d21146e04608d0)
theorem p40_4 : PowerClaim 5 F R39 4 r40_4 := by
  exact mulStep 5 F r40_2 r40_2 r40_4 (encodedSized 8 4 94 0x830988b4522e10dc0800d35238e000490a8936842a464982032309144b31930b093253) R39 8 2 2 4 (by decide) p40_2 p40_2 (by decide)
theorem p40_5 : PowerClaim 5 F R39 5 R40 := by
  exact mulStep 5 F r40_4 R39 R40 (encodedSized 8 4 94 0xa84b6845214d45092da81006071985964910408170b09968342332369365226429c713) R39 8 4 1 5 (by decide) p40_4 u40 (by decide)
theorem frob40 : FrobClaim 5 F 40 R40 :=
  powerStepAt 5 F R39 R40 39 40 (by decide) frob39 p40_5
def R41 : Digits := (encodedSized 8 4 95 0x4b4d94520040015014934a47002ca61381b40b85102160c4620007200dc9122c060b659)
theorem u41 : PowerClaim 5 F R40 1 R40 := powOneStep 5 _ _
def r41_2 : Digits := (encodedSized 8 4 95 0xe442000a1236c081212006369051a04880285046270a2dc30a2228a461265940b2c1822)
theorem p41_2 : PowerClaim 5 F R40 2 r41_2 := by
  exact mulStep 5 F R40 R40 r41_2 (encodedSized 8 4 94 0x212620186988d164c71989888a0d10d46993106440238994816596c0408521264298243) R40 8 1 1 2 (by decide) u41 u41 (by decide)
def r41_4 : Digits := (encodedSized 8 4 95 0x834a10088c89004a10227010a12cc25805830400471c8244c291361a3030da2c08e441a)
theorem p41_4 : PowerClaim 5 F R40 4 r41_4 := by
  exact mulStep 5 F r41_2 r41_2 r41_4 (encodedSized 8 4 94 0x246622a22148d16415118d14a36d94518e184072080a0c44604da10450a2232936e360c) R40 8 2 2 4 (by decide) p41_2 p41_2 (by decide)
theorem p41_5 : PowerClaim 5 F R40 5 R41 := by
  exact mulStep 5 F r41_4 R40 R41 (encodedSized 8 4 94 0xa0416c288c06472349484809c4a440470a2c18c82142c40c84928c98488992e24a005a) R40 8 4 1 5 (by decide) p41_4 u41 (by decide)
theorem frob41 : FrobClaim 5 F 41 R41 :=
  powerStepAt 5 F R40 R41 40 41 (by decide) frob40 p41_5
def R42 : Digits := (encodedSized 8 4 94 0x142d166425b65c7242238d926405452102090c64222210a0436110d011880240a0e10d9)
theorem u42 : PowerClaim 5 F R41 1 R41 := powOneStep 5 _ _
def r42_2 : Digits := (encodedSized 8 4 95 0xe12994126137086c931481c6180636c00d92a401209151205829109c85b6c30542db84a)
theorem p42_2 : PowerClaim 5 F R41 2 r42_2 := by
  exact mulStep 5 F R41 R41 r42_2 (encodedSized 8 4 94 0xa81481c00b3114d444809a31b0db45122044a0e429264929150004201031849a908443) R41 8 1 1 2 (by decide) u42 u42 (by decide)
def r42_4 : Digits := (encodedSized 8 4 95 0x5125b0094d311121950c0d82a30942106c300145249201c11a6e111001064c30a71c614)
theorem p42_4 : PowerClaim 5 F R41 4 r42_4 := by
  exact mulStep 5 F r42_2 r42_2 r42_4 (encodedSized 8 4 94 0x240505092c909392488a22451088a01b4e33218232040642a46584199216ca2e0722620) R41 8 2 2 4 (by decide) p42_2 p42_2 (by decide)
theorem p42_5 : PowerClaim 5 F R41 5 R42 := by
  exact mulStep 5 F r42_4 R41 R42 (encodedSized 8 4 94 0xb6a470c29c00189b0c49082582844548532407028cc44c4d82c0681081824840324051) R41 8 4 1 5 (by decide) p42_4 u42 (by decide)
theorem frob42 : FrobClaim 5 F 42 R42 :=
  powerStepAt 5 F R41 R42 41 42 (by decide) frob41 p42_5
def R43 : Digits := (encodedSized 8 4 95 0xdc6098d89186180840d40d36186496a00510938240d14a051012162266071181825b020)
theorem u43 : PowerClaim 5 F R42 1 R42 := powOneStep 5 _ _
def r43_2 : Digits := (encodedSized 8 4 95 0x8010a0d29008c009b71c21c41110c30365231c4988a46e21108d84e04c22d325441491a)
theorem p43_2 : PowerClaim 5 F R42 2 r43_2 := by
  exact mulStep 5 F R42 R42 r43_2 (encodedSized 8 4 92 0x8595202636020132816602840249096592420244da65920c0488a36db81109b5212cb) R42 8 1 1 2 (by decide) u43 u43 (by decide)
def r43_4 : Digits := (encodedSized 8 4 95 0x10949185121b71366204400365c05b70205201405330389189a21b46220b8a204a09228a)
theorem p43_4 : PowerClaim 5 F R42 4 r43_4 := by
  exact mulStep 5 F r43_2 r43_2 r43_4 (encodedSized 8 4 94 0x207202d18cc4c08d86c490c8900db89b06028120209b6498c421a8d428949200a242114) R42 8 2 2 4 (by decide) p43_2 p43_2 (by decide)
theorem p43_5 : PowerClaim 5 F R42 5 R43 := by
  exact mulStep 5 F r43_4 R42 R43 (encodedSized 8 4 93 0x36436640210e18c389c2028dc4e02144a18224612036d28a00d02c200008a8a072400c) R42 8 4 1 5 (by decide) p43_4 u43 (by decide)
theorem frob43 : FrobClaim 5 F 43 R43 :=
  powerStepAt 5 F R42 R43 42 43 (by decide) frob42 p43_5
def R44 : Digits := (encodedSized 8 4 95 0xa020a89968b28c0c242326284a0d091c8a128109b4498030642ca8446a369b90b4a48ca)
theorem u44 : PowerClaim 5 F R43 1 R43 := powOneStep 5 _ _
def r44_2 : Digits := (encodedSized 8 4 95 0x988236082e271a8ca5232db2984dc9234610400414d36d085330b0c88832e35042a38c1)
theorem p44_2 : PowerClaim 5 F R43 2 r44_2 := by
  exact mulStep 5 F R43 R43 r44_2 (encodedSized 8 4 94 0x2328c10a6082d04e26223017108e28e43030084c470328b6a0252293862861909862683) R43 8 1 1 2 (by decide) u44 u44 (by decide)
def r44_4 : Digits := (encodedSized 8 4 95 0xc38592c968926445824089a70444940945088b25a8c042461a6521202c961809b00a2e4)
theorem p44_4 : PowerClaim 5 F R43 4 r44_4 := by
  exact mulStep 5 F r44_2 r44_2 r44_4 (encodedSized 8 4 94 0x225126520c301284b6928918c490446471228281c0c960b3042a331949440c310700314) R43 8 2 2 4 (by decide) p44_2 p44_2 (by decide)
theorem p44_5 : PowerClaim 5 F R43 5 R44 := by
  exact mulStep 5 F r44_4 R43 R44 (encodedSized 8 4 94 0x2488889465165925c5216801134da90a49164a80b2d88582944c302268151a70b68b6c1) R43 8 4 1 5 (by decide) p44_4 u44 (by decide)
theorem frob44 : FrobClaim 5 F 44 R44 :=
  powerStepAt 5 F R43 R44 43 44 (by decide) frob43 p44_5
def R45 : Digits := (encodedSized 8 4 94 0x136620594815011098200920c468270001c8c360981a6dc40841430c85c2cc09400305b)
theorem u45 : PowerClaim 5 F R44 1 R44 := powOneStep 5 _ _
def r45_2 : Digits := (encodedSized 8 4 95 0x5332202031185c0820988d30a38946804d96904802d28486a108c2036441148dc823208)
theorem p45_2 : PowerClaim 5 F R44 2 r45_2 := by
  exact mulStep 5 F R44 R44 r45_2 (encodedSized 8 4 94 0x218218e39240232905148599194890827230cb48a0e128105a85c0da3218a04d24a008b) R44 8 1 1 2 (by decide) u45 u45 (by decide)
def r45_4 : Digits := (encodedSized 8 4 94 0x1130c69848285a2d340388a49248348b9240108918492cc84c6d88624c231a08110b80a)
theorem p45_4 : PowerClaim 5 F R44 4 r45_4 := by
  exact mulStep 5 F r45_2 r45_2 r45_4 (encodedSized 8 4 94 0xc4d02492920216408230147122d26c30230a040a2d291364c84b8d468900a7022c0119) R44 8 2 2 4 (by decide) p45_2 p45_2 (by decide)
theorem p45_5 : PowerClaim 5 F R44 5 R45 := by
  exact mulStep 5 F r45_4 R44 R45 (encodedSized 8 4 93 0x411c05c31141041270049c72231b2dc6ca6a062129b6589100e00482e3919502520252) R44 8 4 1 5 (by decide) p45_4 u45 (by decide)
theorem frob45 : FrobClaim 5 F 45 R45 :=
  powerStepAt 5 F R44 R45 44 45 (by decide) frob44 p45_5
def R46 : Digits := (encodedSized 8 4 95 0x829109128e389140340368168410925960331128281822271c8c94401116c268828c703)
theorem u46 : PowerClaim 5 F R45 1 R45 := powOneStep 5 _ _
def r46_2 : Digits := (encodedSized 8 4 95 0xd48c16206490934196110c04120992482d231211490a80a49a8588e02015001118dc444)
theorem p46_2 : PowerClaim 5 F R45 2 r46_2 := by
  exact mulStep 5 F R45 R45 r46_2 (encodedSized 8 4 92 0x8a06d17012db2436a422011209328a0014194e480b31a6a305171a4d064c0495230c8) R45 8 1 1 2 (by decide) u46 u46 (by decide)
def r46_4 : Digits := (encodedSized 8 4 95 0x9b6828da50a08200a3198d060c29a65b6190c850131908225970152346049b80a65b524)
theorem p46_4 : PowerClaim 5 F R45 4 r46_4 := by
  exact mulStep 5 F r46_2 r46_2 r46_4 (encodedSized 8 4 94 0x222ca2c98484448828e471a68831871c1048d30820d968a32448b4508d128921a8c3054) R45 8 2 2 4 (by decide) p46_2 p46_2 (by decide)
theorem p46_5 : PowerClaim 5 F R45 5 R46 := by
  exact mulStep 5 F r46_4 R45 R46 (encodedSized 8 4 93 0x452050130351b2190806a46c288004a0542612044209146584e46a04c388b20b25a11b) R45 8 4 1 5 (by decide) p46_4 u46 (by decide)
theorem frob46 : FrobClaim 5 F 46 R46 :=
  powerStepAt 5 F R45 R46 45 46 (by decide) frob45 p46_5
def R47 : Digits := (encodedSized 8 4 95 0x842e48d24d29128d269a4509114c04185198832612938a24d86648005048dc4d02da212)
theorem u47 : PowerClaim 5 F R46 1 R46 := powOneStep 5 _ _
def r47_2 : Digits := (encodedSized 8 4 95 0xd98236a040b24b0c82822500e280a90321110c6538492138cb88941048446021445b0ca)
theorem p47_2 : PowerClaim 5 F R46 2 r47_2 := by
  exact mulStep 5 F R46 R46 r47_2 (encodedSized 8 4 94 0x202200a49086440da25310208232129189a21b8d960b6432c44880e364b09230020201c) R46 8 1 1 2 (by decide) u47 u47 (by decide)
def r47_4 : Digits := (encodedSized 8 4 95 0x11150b4c05222844e20202427236906090d96029014818827086483088622d40e269c09b)
theorem p47_4 : PowerClaim 5 F R46 4 r47_4 := by
  exact mulStep 5 F r47_2 r47_2 r47_4 (encodedSized 8 4 94 0x2360c3088614914484820c92c49100d849308b88852069069261c4d82dc6888548a1052) R46 8 2 2 4 (by decide) p47_2 p47_2 (by decide)
theorem p47_5 : PowerClaim 5 F R46 5 R47 := by
  exact mulStep 5 F r47_4 R46 R47 (encodedSized 8 4 94 0x1c2240586d969b31b45825b6046232512636600008d130929941269466360b3202d9324) R46 8 4 1 5 (by decide) p47_4 u47 (by decide)
theorem frob47 : FrobClaim 5 F 47 R47 :=
  powerStepAt 5 F R46 R47 46 47 (by decide) frob46 p47_5
def R48 : Digits := (encodedSized 8 4 94 0x1a0192cb51c8e14816a27098930e41000c965b4441224828c342308980250008c91b650)
theorem u48 : PowerClaim 5 F R47 1 R47 := powOneStep 5 _ _
def r48_2 : Digits := (encodedSized 8 4 94 0x1b6e02d12cc91c2d209032461a70a4c27242ca9148c13112e10480622d20438202096a2)
theorem p48_2 : PowerClaim 5 F R47 2 r48_2 := by
  exact mulStep 5 F R47 R47 r48_2 (encodedSized 8 4 94 0x208dc8430e12996010c86e14218614c88e34d34c062029a68160a8d40500d41240c429c) R47 8 1 1 2 (by decide) u48 u48 (by decide)
def r48_4 : Digits := (encodedSized 8 4 95 0xc96c04528d46984da30b8da01c2982584216c182166421c6a149301289b6538da21b481)
theorem p48_4 : PowerClaim 5 F R47 4 r48_4 := by
  exact mulStep 5 F r48_2 r48_2 r48_4 (encodedSized 8 4 92 0x8c12e420c51c8da6640542c02a431380864b2db40449c31a44a6403082c30490e2651) R47 8 2 2 4 (by decide) p48_2 p48_2 (by decide)
theorem p48_5 : PowerClaim 5 F R47 5 R48 := by
  exact mulStep 5 F r48_4 R47 R48 (encodedSized 8 4 94 0xa2d14e38c40100988d20a35186c810801271c2d140a49b8a381241884c8825134db104) R47 8 4 1 5 (by decide) p48_4 u48 (by decide)
theorem frob48 : FrobClaim 5 F 48 R48 :=
  powerStepAt 5 F R47 R48 47 48 (by decide) frob47 p48_5
def R49 : Digits := (encodedSized 8 4 94 0x197024d08a170c8013114a284081980251b6084845110d98c84649140c431c3104d0862)
theorem u49 : PowerClaim 5 F R48 1 R48 := powOneStep 5 _ _
def r49_2 : Digits := (encodedSized 8 4 95 0x438e45206c182420b09485265369b2c11182984a485371a08b00b0e366302111c0d349a)
theorem p49_2 : PowerClaim 5 F R48 2 r49_2 := by
  exact mulStep 5 F R48 R48 r49_2 (encodedSized 8 4 92 0x89329c2042d088b4914234897028509220448991116cb00125c308080063050913861) R48 8 1 1 2 (by decide) u49 u49 (by decide)
def r49_4 : Digits := (encodedSized 8 4 95 0x4b7091038844c80d80dc1138245138d12824dc20088945240c10c0c28420632228990d8)
theorem p49_4 : PowerClaim 5 F R48 4 r49_4 := by
  exact mulStep 5 F r49_2 r49_2 r49_4 (encodedSized 8 4 94 0x872329c84c68a81b48a8ca84080840a09981c64c71320220a11211992164c68165251b) R48 8 2 2 4 (by decide) p49_2 p49_2 (by decide)
theorem p49_5 : PowerClaim 5 F R48 5 R49 := by
  exact mulStep 5 F r49_4 R48 R49 (encodedSized 8 4 93 0x309c6896c228460a06091c41045400a81a88a0c960c8428180c831489145a098808291) R48 8 4 1 5 (by decide) p49_4 u49 (by decide)
theorem frob49 : FrobClaim 5 F 49 R49 :=
  powerStepAt 5 F R48 R49 48 49 (by decide) frob48 p49_5
def R50 : Digits := (encodedSized 8 4 93 0x364a6ca6ca8d248a2db3016232111234d85120d268b64144a71b48b0da6c34524d2710)
theorem u50 : PowerClaim 5 F R49 1 R49 := powOneStep 5 _ _
def r50_2 : Digits := (encodedSized 8 4 95 0x10a61a28c0d150384361950c4c42a405389480a1240d245a5110e284a28240944812224c)
theorem p50_2 : PowerClaim 5 F R49 2 r50_2 := by
  exact mulStep 5 F R49 R49 r50_2 (encodedSized 8 4 92 0x8518e28002a36ca32302024c8100e320a8c184149b1118d90a16934dc9199128932c0) R49 8 1 1 2 (by decide) u50 u50 (by decide)
def r50_4 : Digits := (encodedSized 8 4 94 0x1886468260944c51402104a65828b8c320105a2043144cb64484382209c6cb80b0d048a)
theorem p50_4 : PowerClaim 5 F R49 4 r50_4 := by
  exact mulStep 5 F r50_2 r50_2 r50_4 (encodedSized 8 4 94 0xb8248da44384330b40864a7102d982140365c69164c88891990120001c86424c498023) R49 8 2 2 4 (by decide) p50_2 p50_2 (by decide)
theorem p50_5 : PowerClaim 5 F R49 5 R50 := by
  exact mulStep 5 F r50_4 R49 R50 (encodedSized 8 4 92 0x8e46a488809361488c0014514db41a25025844a50922226411c5146924616220998cb) R49 8 4 1 5 (by decide) p50_4 u50 (by decide)
theorem frob50 : FrobClaim 5 F 50 R50 :=
  powerStepAt 5 F R49 R50 49 50 (by decide) frob49 p50_5
def R51 : Digits := (encodedSized 8 4 94 0x826065031406209181261810c1184cb7088144a189c48b6490cc1108c88a031c614810)
theorem u51 : PowerClaim 5 F R50 1 R50 := powOneStep 5 _ _
def r51_2 : Digits := (encodedSized 8 4 94 0x148c94e48928048c02e28c201a65901c70866489424b4cc2822da4db41c6832928c9851)
theorem p51_2 : PowerClaim 5 F R50 2 r51_2 := by
  exact mulStep 5 F R50 R50 r51_2 (encodedSized 8 4 90 0x236838a10c42c081b21000145a4a124b44229230c9247113112480100d409429448b) R50 8 1 1 2 (by decide) u51 u51 (by decide)
def r51_4 : Digits := (encodedSized 8 4 95 0x592a380c0a46d92e020a2e309149a2e090b91164b8198610e30996194dc293683401922)
theorem p51_4 : PowerClaim 5 F R50 4 r51_4 := by
  exact mulStep 5 F r51_2 r51_2 r51_4 (encodedSized 8 4 92 0x8405220a444c0428920da2626038c94a02614943009196126542602a0284660448403) R50 8 2 2 4 (by decide) p51_2 p51_2 (by decide)
theorem p51_5 : PowerClaim 5 F R50 5 R51 := by
  exact mulStep 5 F r51_4 R50 R51 (encodedSized 8 4 92 0x6a28e345b8e306020149a65c41332422320a62368b01b4646515148904586c468c0a0) R50 8 4 1 5 (by decide) p51_4 u51 (by decide)
theorem frob51 : FrobClaim 5 F 51 R51 :=
  powerStepAt 5 F R50 R51 50 51 (by decide) frob50 p51_5
def R52 : Digits := (encodedSized 8 4 95 0x416810924c18c36cc05c90871970309b32284a7202e30e34436c090a24a80a04b019262)
theorem u52 : PowerClaim 5 F R51 1 R51 := powOneStep 5 _ _
def r52_2 : Digits := (encodedSized 8 4 95 0x11481a49b0645118cb3042dc5122126e16d32988dc61332420b5210898d211a48041b6c9)
theorem p52_2 : PowerClaim 5 F R51 2 r52_2 := by
  exact mulStep 5 F R51 R51 r52_2 (encodedSized 8 4 92 0x2230990e189a4018146c990060292085044c29b08468964311a29c44100c6428d22db) R51 8 1 1 2 (by decide) u52 u52 (by decide)
def r52_4 : Digits := (encodedSized 8 4 95 0x11c8448548046a30ca8580a12416c24c985a4822634a369261002248a2435023036614e4)
theorem p52_4 : PowerClaim 5 F R51 4 r52_4 := by
  exact mulStep 5 F r52_2 r52_2 r52_4 (encodedSized 8 4 94 0x965429048c2886901004d46e32203130db60908969c49a0182d40e126100148b62104c) R51 8 2 2 4 (by decide) p52_2 p52_2 (by decide)
theorem p52_5 : PowerClaim 5 F R51 5 R52 := by
  exact mulStep 5 F r52_4 R51 R52 (encodedSized 8 4 93 0x46494189192a044c6d16a069842424964c80190040122231241c31491b2085148e1059) R51 8 4 1 5 (by decide) p52_4 u52 (by decide)
theorem frob52 : FrobClaim 5 F 52 R52 :=
  powerStepAt 5 F R51 R52 51 52 (by decide) frob51 p52_5
def R53 : Digits := (encodedSized 8 4 95 0x11409245011c6d809984001408b6e25110d40e06147187236da0a20ca11c06440965b211)
theorem u53 : PowerClaim 5 F R52 1 R52 := powOneStep 5 _ _
def r53_2 : Digits := (encodedSized 8 4 94 0x972291461a05461b71888c85a6532c96808914d941131b4cb11c6d86d045001b48b91b)
theorem p53_2 : PowerClaim 5 F R52 2 r53_2 := by
  exact mulStep 5 F R52 R52 r53_2 (encodedSized 8 4 94 0x888c80a6a40890d23038820434126906204808d340861b80c8d36e131c11c6d291044a) R52 8 1 1 2 (by decide) u53 u53 (by decide)
def r53_4 : Digits := (encodedSized 8 4 94 0x1369468965a0910129118d30830c84440d485a4824cb4628838442d46c02e18948a2413)
theorem p53_4 : PowerClaim 5 F R52 4 r53_4 := by
  exact mulStep 5 F r53_2 r53_2 r53_4 (encodedSized 8 4 92 0x2a47124896820c39098011104a485b0a301865890a28461805b05090962025424a012) R52 8 2 2 4 (by decide) p53_2 p53_2 (by decide)
theorem p53_5 : PowerClaim 5 F R52 5 R53 := by
  exact mulStep 5 F r53_4 R52 R53 (encodedSized 8 4 93 0x27204402e22890a030a4d170208041364a48041189392049b6d410824c49a5038e3498) R52 8 4 1 5 (by decide) p53_4 u53 (by decide)
theorem frob53 : FrobClaim 5 F 53 R53 :=
  powerStepAt 5 F R52 R53 52 53 (by decide) frob52 p53_5
def R54 : Digits := (encodedSized 8 4 93 0x104b81b08861068c11381912028c28964885384160892191071a0d889b3147200d891a)
theorem u54 : PowerClaim 5 F R53 1 R53 := powOneStep 5 _ _
def r54_2 : Digits := (encodedSized 8 4 95 0x4288a6e28d24444920020229024212496ca2e046265092106160989402421920a401492)
theorem p54_2 : PowerClaim 5 F R53 2 r54_2 := by
  exact mulStep 5 F R53 R53 r54_2 (encodedSized 8 4 94 0x971304b2590c44890c429424349b92368926369926471340930b221624290623240823) R53 8 1 1 2 (by decide) u54 u54 (by decide)
def r54_4 : Digits := (encodedSized 8 4 95 0x8168b05101292391350225964a28371c6836db4100219110906184db91a8d34e13130db)
theorem p54_4 : PowerClaim 5 F R53 4 r54_4 := by
  exact mulStep 5 F r54_2 r54_2 r54_4 (encodedSized 8 4 94 0x831a8d41122d109b12411809490b3046483208c38606580936a40da71b49b65c891282) R53 8 2 2 4 (by decide) p54_2 p54_2 (by decide)
theorem p54_5 : PowerClaim 5 F R53 5 R54 := by
  exact mulStep 5 F r54_4 R53 R54 (encodedSized 8 4 94 0x1c60c6895117132106118184644c30ca6214224414996d385468c3120091082d305b712) R53 8 4 1 5 (by decide) p54_4 u54 (by decide)
theorem frob54 : FrobClaim 5 F 54 R54 :=
  powerStepAt 5 F R53 R54 53 54 (by decide) frob53 p54_5
def R55 : Digits := (encodedSized 8 4 95 0x8345a6d366166204211372040485229a6488a02c00200cc24a6523005045215236042d4)
theorem u55 : PowerClaim 5 F R54 1 R54 := powOneStep 5 _ _
def r55_2 : Digits := (encodedSized 8 4 95 0x842dc0a165285a60c6508439048e124130c0883145186482896c96014032a14428a2684)
theorem p55_2 : PowerClaim 5 F R54 2 r55_2 := by
  exact mulStep 5 F R54 R54 r55_2 (encodedSized 8 4 90 0x88d82002440180d464b48805391c41c7001184a32d34c4704308618890701319460) R54 8 1 1 2 (by decide) u55 u55 (by decide)
def r55_4 : Digits := (encodedSized 8 4 95 0x8029c3046009124624226116e30c209b9040196cb90c0a164c0594494208e0310118012)
theorem p55_4 : PowerClaim 5 F R54 4 r55_4 := by
  exact mulStep 5 F r55_2 r55_2 r55_4 (encodedSized 8 4 94 0x208d890231b8da61c69165940b61c7014916818d92d30d022166122284930008c0922cb) R54 8 2 2 4 (by decide) p55_2 p55_2 (by decide)
theorem p55_5 : PowerClaim 5 F R54 5 R55 := by
  exact mulStep 5 F r55_4 R54 R55 (encodedSized 8 4 92 0x4082db11b84c7204240db0928988d10120243010a32d46428532d42d40226d9304488) R54 8 4 1 5 (by decide) p55_4 u55 (by decide)
theorem frob55 : FrobClaim 5 F 55 R55 :=
  powerStepAt 5 F R54 R55 54 55 (by decide) frob54 p55_5
def R56 : Digits := (encodedSized 8 4 95 0x5a9081112a105204825161222430c8da10a7112d48806146e365b4cc51c20265a498891)
theorem u56 : PowerClaim 5 F R55 1 R55 := powOneStep 5 _ _
def r56_2 : Digits := (encodedSized 8 4 95 0x444db8d366424120a9238235222514498a26a090a2540090d188c92288020980b401884)
theorem p56_2 : PowerClaim 5 F R55 2 r56_2 := by
  exact mulStep 5 F R55 R55 r56_2 (encodedSized 8 4 94 0x200834c06c12512816100834986dc0d10632d96935140e071a91b8988ca313662604814) R55 8 1 1 2 (by decide) u56 u56 (by decide)
def r56_4 : Digits := (encodedSized 8 4 94 0x134e068364449411272285b7140180128216244830e42a491010431a2d44886cc8d4523)
theorem p56_4 : PowerClaim 5 F R55 4 r56_4 := by
  exact mulStep 5 F r56_2 r56_2 r56_4 (encodedSized 8 4 94 0x800244c8522904d32d890980351140a80c4c02d06010a425491244348425851a688251) R55 8 2 2 4 (by decide) p56_2 p56_2 (by decide)
theorem p56_5 : PowerClaim 5 F R55 5 R56 := by
  exact mulStep 5 F r56_4 R55 R56 (encodedSized 8 4 93 0x42c16842e389a0916120dc04a6c429b8640a390a22102284025b684282883404114642) R55 8 4 1 5 (by decide) p56_4 u56 (by decide)
theorem frob56 : FrobClaim 5 F 56 R56 :=
  powerStepAt 5 F R55 R56 55 56 (by decide) frob55 p56_5
def R57 : Digits := (encodedSized 8 4 95 0x10c21250c68989b88b9018582a364200191c70981a48806044b4c30c842420382340c89a)
theorem u57 : PowerClaim 5 F R56 1 R56 := powOneStep 5 _ _
def r57_2 : Digits := (encodedSized 8 4 93 0x32cc2910122ca68a8984194d865c26040244131242309c2d20c431148b5184d84d421a)
theorem p57_2 : PowerClaim 5 F R56 2 r57_2 := by
  exact mulStep 5 F R56 R56 r57_2 (encodedSized 8 4 94 0x90c18d832060c2648d03024d421460a31a64a80252184925a82211b72321141b724093) R56 8 1 1 2 (by decide) u57 u57 (by decide)
def r57_4 : Digits := (encodedSized 8 4 95 0x9160491a4d44480a469a0d162282422381120b6942d84044e286489b28a90b4a1452023)
theorem p57_4 : PowerClaim 5 F R56 4 r57_4 := by
  exact mulStep 5 F r57_2 r57_2 r57_4 (encodedSized 8 4 90 0x214d18c021022488c4934d40c952268a51b8198540cc6838e28800d88226924ca88a) R56 8 2 2 4 (by decide) p57_2 p57_2 (by decide)
theorem p57_5 : PowerClaim 5 F R56 5 R57 := by
  exact mulStep 5 F r57_4 R56 R57 (encodedSized 8 4 94 0x130492198c350b8148822cb4a385212420310929b6216c140a8896d28921130536c38e2) R56 8 4 1 5 (by decide) p57_4 u57 (by decide)
theorem frob57 : FrobClaim 5 F 57 R57 :=
  powerStepAt 5 F R56 R57 56 57 (by decide) frob56 p57_5
def R58 : Digits := (encodedSized 8 4 95 0x5b2232020a06ca0d25229232a16ca6d08dc0cb5082c050a1034d14186096886d88d20e1)
theorem u58 : PowerClaim 5 F R57 1 R57 := powOneStep 5 _ _
def r58_2 : Digits := (encodedSized 8 4 95 0x8100c4ca10b8a440c8628cb88388871b0188da04a6c151b2a06e48898214c04cb4d9041)
theorem p58_2 : PowerClaim 5 F R57 2 r58_2 := by
  exact mulStep 5 F R57 R57 r58_2 (encodedSized 8 4 94 0xb0e410008a40c1140c48a28992520210e10e00010cb2a33208214416c201980a4d0321) R57 8 1 1 2 (by decide) u58 u58 (by decide)
def r58_4 : Digits := (encodedSized 8 4 95 0x1006d85018c851c6113102634d88e069c2238e471b2d10592980a01098da8583222834c3)
theorem p58_4 : PowerClaim 5 F R57 4 r58_4 := by
  exact mulStep 5 F r58_2 r58_2 r58_4 (encodedSized 8 4 94 0x205145082526936c401a50c8d150a01291342248a4db5018c86422138d460024924b601) R57 8 2 2 4 (by decide) p58_2 p58_2 (by decide)
theorem p58_5 : PowerClaim 5 F R57 5 R58 := by
  exact mulStep 5 F r58_4 R57 R58 (encodedSized 8 4 94 0xc6189034da90125185b8d805a86462160472201b62421461b6d281a40189c68809a0c0) R57 8 4 1 5 (by decide) p58_4 u58 (by decide)
theorem frob58 : FrobClaim 5 F 58 R58 :=
  powerStepAt 5 F R57 R58 57 58 (by decide) frob57 p58_5
def R59 : Digits := (encodedSized 8 4 95 0xcb89910328c0226594d38a064b50266045000045208c70308c1220d160c0a10134e38d8)
theorem u59 : PowerClaim 5 F R58 1 R58 := powOneStep 5 _ _
def r59_2 : Digits := (encodedSized 8 4 95 0xdb6086c36e48d090c8190632d86514814d90d445c2624598cc8443239112534136d368c)
theorem p59_2 : PowerClaim 5 F R58 2 r59_2 := by
  exact mulStep 5 F R58 R58 r59_2 (encodedSized 8 4 94 0x94d88923118c84c16e40140d824170a9185038d924b71144c8196890044016647116e4) R58 8 1 1 2 (by decide) u59 u59 (by decide)
def r59_4 : Digits := (encodedSized 8 4 95 0x11330225445489b0d86508130096402915032586a40e34e245881081a9108514580dc210)
theorem p59_4 : PowerClaim 5 F R58 4 r59_4 := by
  exact mulStep 5 F r59_2 r59_2 r59_4 (encodedSized 8 4 94 0x230504102086e10d88d84182942dc0028224948d352040a40c09031852451b4246a14d2) R58 8 2 2 4 (by decide) p59_2 p59_2 (by decide)
theorem p59_5 : PowerClaim 5 F R58 5 R59 := by
  exact mulStep 5 F r59_4 R58 R59 (encodedSized 8 4 94 0x248940c128344409104c8608c980a9218e091a42108491429a220861211412889451418) R58 8 4 1 5 (by decide) p59_4 u59 (by decide)
theorem frob59 : FrobClaim 5 F 59 R59 :=
  powerStepAt 5 F R58 R59 58 59 (by decide) frob58 p59_5
def R60 : Digits := (encodedSized 8 4 95 0xd92d27014c30648a10838d23080948e20cc8910014e11125142e16a18d08818cc6a2919)
theorem u60 : PowerClaim 5 F R59 1 R59 := powOneStep 5 _ _
def r60_2 : Digits := (encodedSized 8 4 95 0x5381c04224c21331984851425c24008b88a0a261a6441110c169a50008a30c04a922323)
theorem p60_2 : PowerClaim 5 F R59 2 r60_2 := by
  exact mulStep 5 F R59 R59 r60_2 (encodedSized 8 4 94 0x2144b2482606c020a4e368a29b8d86d412041b12351085400125a31c8246cc9102542d4) R59 8 1 1 2 (by decide) u60 u60 (by decide)
def r60_4 : Digits := (encodedSized 8 4 94 0x1025a2002d249341c2910e06593046408ca1022830c171466088b29932005c4e184c209)
theorem p60_4 : PowerClaim 5 F R59 4 r60_4 := by
  exact mulStep 5 F r60_2 r60_2 r60_4 (encodedSized 8 4 94 0xc50a26270c4522598e38549122d024a09b49c90428860964a45a2192095138e3083689) R59 8 2 2 4 (by decide) p60_2 p60_2 (by decide)
theorem p60_5 : PowerClaim 5 F R59 5 R60 := by
  exact mulStep 5 F r60_4 R59 R60 (encodedSized 8 4 93 0x14546e36c149431a5184998d401189252388a21921b21a7218e18e400a6c225b2e0403) R59 8 4 1 5 (by decide) p60_4 u60 (by decide)
theorem frob60 : FrobClaim 5 F 60 R60 :=
  powerStepAt 5 F R59 R60 59 60 (by decide) frob59 p60_5
def R61 : Digits := (encodedSized 8 4 95 0x1096114496988148588a18646426894212a332364a20171228c8e00d920125b9128e34a4)
theorem u61 : PowerClaim 5 F R60 1 R60 := powOneStep 5 _ _
def r61_2 : Digits := (encodedSized 8 4 95 0x608dc0026421090622897128182628d281b0c30c10144200dc0496142188480108602c1)
theorem p61_2 : PowerClaim 5 F R60 2 r61_2 := by
  exact mulStep 5 F R60 R60 r61_2 (encodedSized 8 4 94 0x2368b30b71b4ca2412434526828099021141034525012417044c90c109b8a41132432d0) R60 8 1 1 2 (by decide) u61 u61 (by decide)
def r61_4 : Digits := (encodedSized 8 4 95 0xc88534235199214c14816d02914dc0c800b9244e08a40846125092218d391450248c108)
theorem p61_4 : PowerClaim 5 F R60 4 r61_4 := by
  exact mulStep 5 F r61_2 r61_2 r61_4 (encodedSized 8 4 94 0xb6020942118023032640914884624d24d290930146321b5198a12042008a491c0c38da) R60 8 2 2 4 (by decide) p61_2 p61_2 (by decide)
theorem p61_5 : PowerClaim 5 F R60 5 R61 := by
  exact mulStep 5 F r61_4 R60 R61 (encodedSized 8 4 94 0x229100d26918d84ca4088126ca4193246504c97013188a48523102c404368269c844122) R60 8 4 1 5 (by decide) p61_4 u61 (by decide)
theorem frob61 : FrobClaim 5 F 61 R61 :=
  powerStepAt 5 F R60 R61 60 61 (by decide) frob60 p61_5
def R62 : Digits := (encodedSized 8 4 94 0x1829125c08370828260c6cc6147184836e289c4994100847240d47220538da2022da319)
theorem u62 : PowerClaim 5 F R61 1 R61 := powOneStep 5 _ _
def r62_2 : Digits := (encodedSized 8 4 95 0x12260b8d348a0c444c5224402433098e18e230470868985970470b2a080369004a120481)
theorem p62_2 : PowerClaim 5 F R61 2 r62_2 := by
  exact mulStep 5 F R61 R61 r62_2 (encodedSized 8 4 94 0xb2c310420a8d948110930c44140440b20a92210c4a22406d99195023118d8000659620) R61 8 1 1 2 (by decide) u62 u62 (by decide)
def r62_4 : Digits := (encodedSized 8 4 95 0x12181b41152084109062124989892451449090404a72182100a4905018244e16db8014d0)
theorem p62_4 : PowerClaim 5 F R61 4 r62_4 := by
  exact mulStep 5 F r62_2 r62_2 r62_4 (encodedSized 8 4 94 0xa8086006e32e120061006171870a32205c4e348b90361a1098e425320b0840cc85904a) R61 8 2 2 4 (by decide) p62_2 p62_2 (by decide)
theorem p62_5 : PowerClaim 5 F R61 5 R62 := by
  exact mulStep 5 F r62_4 R61 R62 (encodedSized 8 4 94 0x891c91491128051b1094d81028e06d860024448925391188066125c4198214883184c3) R61 8 4 1 5 (by decide) p62_4 u62 (by decide)
theorem frob62 : FrobClaim 5 F 62 R62 :=
  powerStepAt 5 F R61 R62 61 62 (by decide) frob61 p62_5
def R63 : Digits := (encodedSized 8 4 95 0x11a6dc81251348a4543084628001035031084d18d23000d824a2e230a1009010e380c510)
theorem u63 : PowerClaim 5 F R62 1 R62 := powOneStep 5 _ _
def r63_2 : Digits := (encodedSized 8 4 95 0x1132c371a4593188034918584a34484614dc2510a285a5226c23188d186205b5238204d3)
theorem p63_2 : PowerClaim 5 F R62 2 r63_2 := by
  exact mulStep 5 F R62 R62 r63_2 (encodedSized 8 4 92 0x8216412608098d401c61a85c68a4484a440228a6d80120e24130a14e124c853299219) R62 8 1 1 2 (by decide) u63 u63 (by decide)
def r63_4 : Digits := (encodedSized 8 4 95 0xc46c281260c0096404a00514d06a410c2626120d868906391391270001104c0490524cc)
theorem p63_4 : PowerClaim 5 F R62 4 r63_4 := by
  exact mulStep 5 F r63_2 r63_2 r63_4 (encodedSized 8 4 94 0x90ca28165b3016122817184da8d27230cc4a041b44041181341451b2c28616d01086d0) R62 8 2 2 4 (by decide) p63_2 p63_2 (by decide)
theorem p63_5 : PowerClaim 5 F R62 5 R63 := by
  exact mulStep 5 F r63_4 R62 R63 (encodedSized 8 4 93 0x40e201064c69965451812450008040470850190c6416c23112ca69360a8c000b84a893) R62 8 4 1 5 (by decide) p63_4 u63 (by decide)
theorem frob63 : FrobClaim 5 F 63 R63 :=
  powerStepAt 5 F R62 R63 62 63 (by decide) frob62 p63_5
def R64 : Digits := (encodedSized 8 4 95 0x10920490409b26408b41a0a360931a2193020e10e266010805104004c0441004da292499)
theorem u64 : PowerClaim 5 F R63 1 R63 := powOneStep 5 _ _
def r64_2 : Digits := (encodedSized 8 4 95 0xa44ca65808c9194a32601045080c34a251a91a7148e251b4016c191a8e191b09c720004)
theorem p64_2 : PowerClaim 5 F R63 2 r64_2 := by
  exact mulStep 5 F R63 R63 r64_2 (encodedSized 8 4 94 0xc4139082c14e22623032944990c090948991150b0a14116c32586914d328048801b282) R63 8 1 1 2 (by decide) u64 u64 (by decide)
def r64_4 : Digits := (encodedSized 8 4 95 0x11b05151c9230846c225320b20c4db08a70405268929b41962380004a68451c4e23134d2)
theorem p64_4 : PowerClaim 5 F R63 4 r64_4 := by
  exact mulStep 5 F r64_2 r64_2 r64_4 (encodedSized 8 4 94 0x2105425a4a031851970c82431a2c94d24648c000c29b9099033242144194144c86c080b) R63 8 2 2 4 (by decide) p64_2 p64_2 (by decide)
theorem p64_5 : PowerClaim 5 F R63 5 R64 := by
  exact mulStep 5 F r64_4 R63 R64 (encodedSized 8 4 94 0xc2416194942a08490106036dc60361b4216dc08c41260265964440c8804e3691892453) R63 8 4 1 5 (by decide) p64_4 u64 (by decide)
theorem frob64 : FrobClaim 5 F 64 R64 :=
  powerStepAt 5 F R63 R64 63 64 (by decide) frob63 p64_5
def R65 : Digits := (encodedSized 8 4 95 0x12281a45c91280c8a465230c6837248d409c22129262131284864b6016089204ca81a69c)
theorem u65 : PowerClaim 5 F R64 1 R64 := powOneStep 5 _ _
def r65_2 : Digits := (encodedSized 8 4 95 0x11b8630634514a20648e450b6db6240112209096e164488a72225884c498004640503643)
theorem p65_2 : PowerClaim 5 F R64 2 r65_2 := by
  exact mulStep 5 F R64 R64 r65_2 (encodedSized 8 4 94 0xb28966101861a48388345b2128a068b2dc2d804412106480b0922514098e205851b451) R64 8 1 1 2 (by decide) u65 u65 (by decide)
def r65_4 : Digits := (encodedSized 8 4 95 0x11c09250a8548d38982cc04b82231489b0d24624d331b9118e3284300220292103000703)
theorem p65_4 : PowerClaim 5 F R64 4 r65_4 := by
  exact mulStep 5 F r65_2 r65_2 r65_4 (encodedSized 8 4 94 0xc11a71365b0c02c285a21851b90c4db4a04cb50868c89c80b8c351061428c50a5108c2) R64 8 2 2 4 (by decide) p65_2 p65_2 (by decide)
theorem p65_5 : PowerClaim 5 F R64 5 R65 := by
  exact mulStep 5 F r65_4 R64 R65 (encodedSized 8 4 94 0x91207088635008818dc9112024c14c064b2e10e08814204d40e311a4635098200c4293) R64 8 4 1 5 (by decide) p65_4 u65 (by decide)
theorem frob65 : FrobClaim 5 F 65 R65 :=
  powerStepAt 5 F R64 R65 64 65 (by decide) frob64 p65_5
def R66 : Digits := (encodedSized 8 4 95 0x9a0d90d20080d250920968c50b8ca70272170b0c829c4d46e28144902c341b2d431a8e4)
theorem u66 : PowerClaim 5 F R65 1 R65 := powOneStep 5 _ _
def r66_2 : Digits := (encodedSized 8 4 95 0x11290a31189925b90a84c6dc8c180b0424234928c47000224a169c45006071c85149050c)
theorem p66_2 : PowerClaim 5 F R65 2 r66_2 := by
  exact mulStep 5 F R65 R65 r66_2 (encodedSized 8 4 94 0xa8e14c48d926151c0944d87032d209c2c031a20431222181b8530c00040222028d860c) R65 8 1 1 2 (by decide) u66 u66 (by decide)
def r66_4 : Digits := (encodedSized 8 4 95 0xda2844a14836d968b2420214c10d921924444b70304011b7237196e08002190d191988c)
theorem p66_4 : PowerClaim 5 F R65 4 r66_4 := by
  exact mulStep 5 F r66_2 r66_2 r66_4 (encodedSized 8 4 94 0x94c190211011a2642a104c0e32e39026dc09425b6e18432e071c10066049a9036e3224) R65 8 2 2 4 (by decide) p66_2 p66_2 (by decide)
theorem p66_5 : PowerClaim 5 F R65 5 R66 := by
  exact mulStep 5 F r66_4 R65 R66 (encodedSized 8 4 94 0x1401c30169384280a2146097092590d384b0426594087024080096c468406464c623024) R65 8 4 1 5 (by decide) p66_4 u66 (by decide)
theorem frob66 : FrobClaim 5 F 66 R66 :=
  powerStepAt 5 F R65 R66 65 66 (by decide) frob65 p66_5
def R67 : Digits := (encodedSized 8 4 94 0x1132210352331a8090988024e310a8016114488a06db0d96c191b50409c2482c88e4463)
theorem u67 : PowerClaim 5 F R66 1 R66 := powOneStep 5 _ _
def r67_2 : Digits := (encodedSized 8 4 92 0x2c029a11c8224e00e38c05214807032a28c312204b70361c5248db26232482089b040)
theorem p67_2 : PowerClaim 5 F R66 2 r67_2 := by
  exact mulStep 5 F R66 R66 r67_2 (encodedSized 8 4 94 0x220012c44c141c4834a28c191c30c0918a20932c16444a430028c72165469430a8518a2) R66 8 1 1 2 (by decide) u67 u67 (by decide)
def r67_4 : Digits := (encodedSized 8 4 94 0x226082820e449864884b1208a13188624820802dc89885a4a23202834d0410300642602)
theorem p67_4 : PowerClaim 5 F R66 4 r67_4 := by
  exact mulStep 5 F r67_2 r67_2 r67_4 (encodedSized 8 4 88 0x24b61871100185a4638d950b0244612c86140202880e12206901228e2863820281) R66 8 2 2 4 (by decide) p67_2 p67_2 (by decide)
theorem p67_5 : PowerClaim 5 F R66 5 R67 := by
  exact mulStep 5 F r67_4 R66 R67 (encodedSized 8 4 93 0x325a2982d00cc24305412369a71b82211341c0488208ca2503030022624942cc509418) R66 8 4 1 5 (by decide) p67_4 u67 (by decide)
theorem frob67 : FrobClaim 5 F 67 R67 :=
  powerStepAt 5 F R66 R67 66 67 (by decide) frob66 p67_5
def R68 : Digits := (encodedSized 8 4 95 0x12385c0c14c481344800131a4032482418c48c94420616432e09242438588e08db2944cb)
theorem u68 : PowerClaim 5 F R67 1 R67 := powOneStep 5 _ _
def r68_2 : Digits := (encodedSized 8 4 95 0x4245c9004e22e104b8a360c11849106120241411c88a4e042361b10200365b4220002a0)
theorem p68_2 : PowerClaim 5 F R67 2 r68_2 := by
  exact mulStep 5 F R67 R67 r68_2 (encodedSized 8 4 92 0x91851962269c45229285841c4e09010438a46d028210b8a404a0c281921b2da2a3843) R67 8 1 1 2 (by decide) u68 u68 (by decide)
def r68_4 : Digits := (encodedSized 8 4 95 0x4289c50c0430d30db2c484869b30a5181040a064270b28329109b4d244890a6d00d1853)
theorem p68_4 : PowerClaim 5 F R67 4 r68_4 := by
  exact mulStep 5 F r68_2 r68_2 r68_4 (encodedSized 8 4 94 0x82088c46912a49132892d925a0a23020818ca6596405004148592246546430984da8cc) R67 8 2 2 4 (by decide) p68_2 p68_2 (by decide)
theorem p68_5 : PowerClaim 5 F R67 5 R68 := by
  exact mulStep 5 F r68_4 R67 R68 (encodedSized 8 4 93 0x231c0446522ca0a129900b6c468b2da4944846522842182986480880a4000698440262) R67 8 4 1 5 (by decide) p68_4 u68 (by decide)
theorem frob68 : FrobClaim 5 F 68 R68 :=
  powerStepAt 5 F R67 R68 67 68 (by decide) frob67 p68_5
def R69 : Digits := (encodedSized 8 4 95 0xdb6536246a121331884452268211b2826212da20950b24b44b05c50c5111090dc6a06c3)
theorem u69 : PowerClaim 5 F R68 1 R68 := powOneStep 5 _ _
def r69_2 : Digits := (encodedSized 8 4 95 0xc82590882a420a6dc4a181b46150088c20c2dc6a23206a28e331c90421b66270884b89b)
theorem p69_2 : PowerClaim 5 F R68 2 r69_2 := by
  exact mulStep 5 F R68 R68 r69_2 (encodedSized 8 4 94 0xa4598144013147219027232942d930129389152420900c8d80984922a169c09c5028ca) R68 8 1 1 2 (by decide) u69 u69 (by decide)
def r69_4 : Digits := (encodedSized 8 4 95 0x1138042907218c35120528191113193039002a161b6c449c51a21c5112d34d10d845b012)
theorem p69_4 : PowerClaim 5 F R68 4 r69_4 := by
  exact mulStep 5 F r69_2 r69_2 r69_4 (encodedSized 8 4 94 0x218a145490490a5200821000cc2621040a46c16611140912840138a150400c849302814) R68 8 2 2 4 (by decide) p69_2 p69_2 (by decide)
theorem p69_5 : PowerClaim 5 F R68 5 R69 := by
  exact mulStep 5 F r69_4 R68 R69 (encodedSized 8 4 94 0xc91210c8989116223046ca88170c7232531218088d14e22928640826c469831a449689) R68 8 4 1 5 (by decide) p69_4 u69 (by decide)
theorem frob69 : FrobClaim 5 F 69 R69 :=
  powerStepAt 5 F R68 R69 68 69 (by decide) frob68 p69_5
def R70 : Digits := (encodedSized 8 4 95 0x8c6092d80ca6138622a22d92e10612d811c21964929b48388809108400a91c7216008d8)
theorem u70 : PowerClaim 5 F R69 1 R69 := powOneStep 5 _ _
def r70_2 : Digits := (encodedSized 8 4 95 0x9460206108910a2ca4992da0db4c40919022108426634100086c94db8a18d96c1248482)
theorem p70_2 : PowerClaim 5 F R69 2 r70_2 := by
  exact mulStep 5 F R69 R69 r70_2 (encodedSized 8 4 94 0x2305a8196a128a49910a92331b4e12e469222191c64c28c0a38d89198d02203208e0004) R69 8 1 1 2 (by decide) u70 u70 (by decide)
def r70_4 : Digits := (encodedSized 8 4 95 0x9430324029389282290c3204db2592448e00246a46a21040622e00a19202934924da692)
theorem p70_4 : PowerClaim 5 F R69 4 r70_4 := by
  exact mulStep 5 F r70_2 r70_2 r70_4 (encodedSized 8 4 94 0x236e28496646d08c191105889a2d860c6da2412126627035090880188404d489b09b00c) R69 8 2 2 4 (by decide) p70_2 p70_2 (by decide)
theorem p70_5 : PowerClaim 5 F R69 5 R70 := by
  exact mulStep 5 F r70_4 R69 R70 (encodedSized 8 4 94 0xa2940136db21c42390b7132e16c326141a8199040e40a145149390860372445845308a) R69 8 4 1 5 (by decide) p70_4 u70 (by decide)
theorem frob70 : FrobClaim 5 F 70 R70 :=
  powerStepAt 5 F R69 R70 69 70 (by decide) frob69 p70_5
def R71 : Digits := (encodedSized 8 4 95 0xa328a08a4a44410610c24532813209028d865441245900121228a02030a08810a0e3003)
theorem u71 : PowerClaim 5 F R70 1 R70 := powOneStep 5 _ _
def r71_2 : Digits := (encodedSized 8 4 94 0x2042380925a0e20548998087101230c40924634db4949118612938514da708524291102)
theorem p71_2 : PowerClaim 5 F R70 2 r71_2 := by
  exact mulStep 5 F R70 R70 r71_2 (encodedSized 8 4 94 0x2409c02310826188c30245a4db6c88c00230918431002e282245268a89290011b111681) R70 8 1 1 2 (by decide) u71 u71 (by decide)
def r71_4 : Digits := (encodedSized 8 4 94 0x1428091b6c16c902172004a6012d989a90b6506e449968390909850a0cb644610521021)
theorem p71_4 : PowerClaim 5 F R70 4 r71_4 := by
  exact mulStep 5 F r71_2 r71_2 r71_4 (encodedSized 8 4 92 0x2191098949126840a390b0847080900a02c86620220c14148944d951021210b293311) R70 8 2 2 4 (by decide) p71_2 p71_2 (by decide)
theorem p71_5 : PowerClaim 5 F R70 5 R71 := by
  exact mulStep 5 F r71_4 R70 R71 (encodedSized 8 4 93 0x408c4942898e009c0198004e04224412518611084421124402e36882835190d82194cc) R70 8 4 1 5 (by decide) p71_4 u71 (by decide)
theorem frob71 : FrobClaim 5 F 71 R71 :=
  powerStepAt 5 F R70 R71 70 71 (by decide) frob70 p71_5
def R72 : Digits := (encodedSized 8 4 95 0x400e38038088122c829364b80368c10b0c10622436c16c20925186424db51210a11a29c)
theorem u72 : PowerClaim 5 F R71 1 R71 := powOneStep 5 _ _
def r72_2 : Digits := (encodedSized 8 4 95 0x830c96da69410241264071145868a8c040a6d206325a70224321c224899481848091904)
theorem p72_2 : PowerClaim 5 F R71 2 r72_2 := by
  exact mulStep 5 F R71 R71 r72_2 (encodedSized 8 4 94 0x213037142cc8e270282465c4c328b86332205c6c13114a121a4043018e091b4a14d3480) R71 8 1 1 2 (by decide) u72 u72 (by decide)
def r72_4 : Digits := (encodedSized 8 4 95 0x608814004c121b70c2206d384a69c6a06d08449000000d38241121016102db48a7148ca)
theorem p72_4 : PowerClaim 5 F R71 4 r72_4 := by
  exact mulStep 5 F r72_2 r72_2 r72_4 (encodedSized 8 4 94 0x2011a91350071420445261b6d94018c20492532510906914616814e184309c0e226371b) R71 8 2 2 4 (by decide) p72_2 p72_2 (by decide)
theorem p72_5 : PowerClaim 5 F R71 5 R72 := by
  exact mulStep 5 F r72_4 R71 R72 (encodedSized 8 4 94 0x126820ca4916a085209a40981c9234e02d471a0a26c141a8940c30c88d2454882323084) R71 8 4 1 5 (by decide) p72_4 u72 (by decide)
theorem frob72 : FrobClaim 5 F 72 R72 :=
  powerStepAt 5 F R71 R72 71 72 (by decide) frob71 p72_5
def R73 : Digits := (encodedSized 8 4 95 0x5b69b2028224012244da20b8136e16c02a34103125109244824183180a32dc10c293300)
theorem u73 : PowerClaim 5 F R72 1 R72 := powOneStep 5 _ _
def r73_2 : Digits := (encodedSized 8 4 95 0x10244451c4994a00d14a361249245c6623006022c98612585106dc6920a142065c4d32da)
theorem p73_2 : PowerClaim 5 F R72 2 r73_2 := by
  exact mulStep 5 F R72 R72 r73_2 (encodedSized 8 4 94 0x845a4614a180a4232526508620cc4cb0948c888c3138a02214098182a30542c08d4613) R72 8 1 1 2 (by decide) u73 u73 (by decide)
def r73_4 : Digits := (encodedSized 8 4 94 0x1931c69805a92210285b71c6dc50c8a411889b64a89168b6e431369160151a71c81b454)
theorem p73_4 : PowerClaim 5 F R72 4 r73_4 := by
  exact mulStep 5 F r73_2 r73_2 r73_4 (encodedSized 8 4 94 0x868821285a0c04d10d36da62264440b2216523208c241a11808145a69124971449b000) R72 8 2 2 4 (by decide) p73_2 p73_2 (by decide)
theorem p73_5 : PowerClaim 5 F R72 5 R73 := by
  exact mulStep 5 F r73_4 R72 R73 (encodedSized 8 4 93 0x32a141120c4604cb52265352084932281c70c4906210d088964b4d0458119464844082) R72 8 4 1 5 (by decide) p73_4 u73 (by decide)
theorem frob73 : FrobClaim 5 F 73 R73 :=
  powerStepAt 5 F R72 R73 72 73 (by decide) frob72 p73_5
def R74 : Digits := (encodedSized 8 4 95 0x5828131902428121c04a7104624ca30b8400024c305a6540d84582829032584900dc6a3)
theorem u74 : PowerClaim 5 F R73 1 R73 := powOneStep 5 _ _
def r74_2 : Digits := (encodedSized 8 4 93 0x160964131a9232d80940044db11c44900390032109a0994426a05094608c28848c4889)
theorem p74_2 : PowerClaim 5 F R73 2 r74_2 := by
  exact mulStep 5 F R73 R73 r74_2 (encodedSized 8 4 94 0x94a08616420d365209941a6a40a22945220dc65360a0c101391c8580040ca08430b89b) R73 8 1 1 2 (by decide) u74 u74 (by decide)
def r74_4 : Digits := (encodedSized 8 4 95 0x10168b8406217180a46d882304a7020d930a9244e088b698291288620292663200043408)
theorem p74_4 : PowerClaim 5 F R73 4 r74_4 := by
  exact mulStep 5 F r74_2 r74_2 r74_4 (encodedSized 8 4 90 0x92210140004542118d290491284a65a91c29b90c8406d301110172468065a262712) R73 8 2 2 4 (by decide) p74_2 p74_2 (by decide)
theorem p74_5 : PowerClaim 5 F R73 5 R74 := by
  exact mulStep 5 F r74_4 R73 R74 (encodedSized 8 4 94 0x222585239000931080422087204634934c301c0d11094cc65c419824663643202043914) R73 8 4 1 5 (by decide) p74_4 u74 (by decide)
theorem frob74 : FrobClaim 5 F 74 R74 :=
  powerStepAt 5 F R73 R74 73 74 (by decide) frob73 p74_5
def R75 : Digits := (encodedSized 8 4 95 0x607106c945c89350249a0516d44944512cc4084d46638086044db24c6db4a2921708422)
theorem u75 : PowerClaim 5 F R74 1 R74 := powOneStep 5 _ _
def r75_2 : Digits := (encodedSized 8 4 95 0x5228b49490848b68308c01961200b64450b2c36514a401b10968900361970211b41c08c)
theorem p75_2 : PowerClaim 5 F R74 2 r75_2 := by
  exact mulStep 5 F R74 R74 r75_2 (encodedSized 8 4 94 0x920926311065a71b04848451489401b88344041a4a48d31092817118d36d9711682088) R74 8 1 1 2 (by decide) u75 u75 (by decide)
def r75_4 : Digits := (encodedSized 8 4 95 0xc28484138608ca6016e386024850071901324305b9095198db62261809229a6612ca4a2)
theorem p75_4 : PowerClaim 5 F R74 4 r75_4 := by
  exact mulStep 5 F r75_2 r75_2 r75_4 (encodedSized 8 4 94 0xc1248c38088a384a2d90db00906232445b65c0c16932a391b4e30c42e060010c4e025b) R74 8 2 2 4 (by decide) p75_2 p75_2 (by decide)
theorem p75_5 : PowerClaim 5 F R74 5 R75 := by
  exact mulStep 5 F r75_4 R74 R75 (encodedSized 8 4 94 0x1c71c4d86c42098542830036042e22a48a39148806032846630116d300b0c92134204d3) R74 8 4 1 5 (by decide) p75_4 u75 (by decide)
theorem frob75 : FrobClaim 5 F 75 R75 :=
  powerStepAt 5 F R74 R75 74 75 (by decide) frob74 p75_5
def R76 : Digits := (encodedSized 8 4 95 0x998c06da8a302324341049980031069a10a8432d26d169328000a6d20612e36e30530a3)
theorem u76 : PowerClaim 5 F R75 1 R75 := powOneStep 5 _ _
def r76_2 : Digits := (encodedSized 8 4 94 0x188c224185364c4d49240d492300862160165124480c65245a6482d22d345c49c8218a1)
theorem p76_2 : PowerClaim 5 F R75 2 r76_2 := by
  exact mulStep 5 F R75 R75 r76_2 (encodedSized 8 4 94 0xb6e46d14222122d06c10512102904e20138486e150991c2526e349384981c6524c9621) R75 8 1 1 2 (by decide) u76 u76 (by decide)
def r76_4 : Digits := (encodedSized 8 4 92 0x6500492d13238480e110b80170229c8530c032470004486371b52021b28c690890309)
theorem p76_4 : PowerClaim 5 F R75 4 r76_4 := by
  exact mulStep 5 F r76_2 r76_2 r76_4 (encodedSized 8 4 92 0x8124a16487214582d40c20988c30518d05182dc10c21928a2e425c9088c00022a38a0) R75 8 2 2 4 (by decide) p76_2 p76_2 (by decide)
theorem p76_5 : PowerClaim 5 F R75 5 R76 := by
  exact mulStep 5 F r76_4 R75 R76 (encodedSized 8 4 91 0xda2430633018632122516db4120622230044d40cb2529212d2824640892091218863) R75 8 4 1 5 (by decide) p76_4 u76 (by decide)
theorem frob76 : FrobClaim 5 F 76 R76 :=
  powerStepAt 5 F R75 R76 75 76 (by decide) frob75 p76_5
def R77 : Digits := (encodedSized 8 4 95 0x9124420981c6242840010dc2c202441950c6ca6a28842634446519086d309c20c21108b)
theorem u77 : PowerClaim 5 F R76 1 R76 := powOneStep 5 _ _
def r77_2 : Digits := (encodedSized 8 4 95 0x11a71b84891340c81a6594e26c86640e088b64065000a42284404c46289268868c8e229c)
theorem p77_2 : PowerClaim 5 F R76 2 r77_2 := by
  exact mulStep 5 F R76 R76 r77_2 (encodedSized 8 4 94 0x2221b6d29004138648e326488c9040cc66344b80448c91491246030c0186101012d3890) R76 8 1 1 2 (by decide) u77 u77 (by decide)
def r77_4 : Digits := (encodedSized 8 4 95 0x8028351c02129a61c01331b1141138644982902a28432546cc1094cb8c009c4018d48cb)
theorem p77_4 : PowerClaim 5 F R76 4 r77_4 := by
  exact mulStep 5 F r77_2 r77_2 r77_4 (encodedSized 8 4 94 0xc40430b7130400d88028818232100180e06630410c32106d929b60241b2506cb411249) R76 8 2 2 4 (by decide) p77_2 p77_2 (by decide)
theorem p77_5 : PowerClaim 5 F R76 5 R77 := by
  exact mulStep 5 F r77_4 R76 R77 (encodedSized 8 4 94 0x2104a4d102065b6db0c30d48c12cc0086d94c16e441081960148c89a6180da0004e24da) R76 8 4 1 5 (by decide) p77_4 u77 (by decide)
theorem frob77 : FrobClaim 5 F 77 R77 :=
  powerStepAt 5 F R76 R77 76 77 (by decide) frob76 p77_5
def R78 : Digits := (encodedSized 8 4 95 0x4351965b2a248365310048290b84b0d069444a3228c36224cc4238c92c210c412421210)
theorem u78 : PowerClaim 5 F R77 1 R77 := powOneStep 5 _ _
def r78_2 : Digits := (encodedSized 8 4 95 0x1028d14042a48106128c071b60c6506d071468c6124a03143002d80c24888e001449a081)
theorem p78_2 : PowerClaim 5 F R77 2 r78_2 := by
  exact mulStep 5 F R77 R77 r78_2 (encodedSized 8 4 94 0x232ca8a46100d100809084a0cb0528cb60b25231129c4928c48812d260c61a481891911) R77 8 1 1 2 (by decide) u78 u78 (by decide)
def r78_4 : Digits := (encodedSized 8 4 95 0x8430469460261241a11941c2824c441822050c90905a26451200444a86368b2d2803253)
theorem p78_4 : PowerClaim 5 F R77 4 r78_4 := by
  exact mulStep 5 F r78_2 r78_2 r78_4 (encodedSized 8 4 94 0x86d112089361951c6482206018ca25a2c40cb6926918028a30900a052084824b1194c9) R77 8 2 2 4 (by decide) p78_2 p78_2 (by decide)
theorem p78_5 : PowerClaim 5 F R77 5 R78 := by
  exact mulStep 5 F r78_4 R77 R78 (encodedSized 8 4 94 0x2471929a8d88c98a040192350284b4d848b04130a0c860a22344166221250b6030896e3) R77 8 4 1 5 (by decide) p78_4 u78 (by decide)
theorem frob78 : FrobClaim 5 F 78 R78 :=
  powerStepAt 5 F R77 R78 77 78 (by decide) frob77 p78_5
def R79 : Digits := (encodedSized 8 4 95 0x436e08814d29208dc1216d872082021a4d05206240e091c2a10497046c12a344a512722)
theorem u79 : PowerClaim 5 F R78 1 R78 := powOneStep 5 _ _
def r79_2 : Digits := (encodedSized 8 4 95 0x510942a024381881a2110882548228c031b00b4a02c228b70888324929164b89009160b)
theorem p79_2 : PowerClaim 5 F R78 2 r79_2 := by
  exact mulStep 5 F R78 R78 r79_2 (encodedSized 8 4 94 0x860984b65b72468c28208885c88926492065c7212224512212916642db2244218d965c) R78 8 1 1 2 (by decide) u79 u79 (by decide)
def r79_4 : Digits := (encodedSized 8 4 95 0x4a0844634490618518116086a26a468940211082402306050a8228986830ca70991b054)
theorem p79_4 : PowerClaim 5 F R78 4 r79_4 := by
  exact mulStep 5 F r79_2 r79_2 r79_4 (encodedSized 8 4 94 0xc6db2231084d34e28824c28998a308b0cc62311a7238c425870990c0816223094c4418) R78 8 2 2 4 (by decide) p79_2 p79_2 (by decide)
theorem p79_5 : PowerClaim 5 F R78 5 R79 := by
  exact mulStep 5 F r79_4 R78 R79 (encodedSized 8 4 94 0x94d26a47190880115244ca8dc6cb1226a38116e32e14240c44e40e14c8701308901899) R78 8 4 1 5 (by decide) p79_4 u79 (by decide)
theorem frob79 : FrobClaim 5 F 79 R79 :=
  powerStepAt 5 F R78 R79 78 79 (by decide) frob78 p79_5
def R80 : Digits := (encodedSized 8 4 95 0x10b72042325c42141a0438e324c00129026185032326141c0138924a05136e2711260223)
theorem u80 : PowerClaim 5 F R79 1 R79 := powOneStep 5 _ _
def r80_2 : Digits := (encodedSized 8 4 95 0x1134042d83100190614a28c90e17080c40e48cb8902416238c821110c0104806e24c371a)
theorem p80_2 : PowerClaim 5 F R79 2 r80_2 := by
  exact mulStep 5 F R79 R79 r80_2 (encodedSized 8 4 94 0x86a391a7126140248a269831b2d40040612e17216e41204a14cc11c71471b90331a50c) R79 8 1 1 2 (by decide) u80 u80 (by decide)
def r80_4 : Digits := (encodedSized 8 4 95 0x1016596202a388a04850a6232084118c261381420232421368009c28a05b2980910d945c)
theorem p80_4 : PowerClaim 5 F R79 4 r80_4 := by
  exact mulStep 5 F r80_2 r80_2 r80_4 (encodedSized 8 4 94 0x904a4da04931804871b85b81b8494808114c12c109a88b2842444c33222e208930a8d8) R79 8 2 2 4 (by decide) p80_2 p80_2 (by decide)
theorem p80_5 : PowerClaim 5 F R79 5 R80 := by
  exact mulStep 5 F r80_4 R79 R80 (encodedSized 8 4 94 0x203000e146442368989084b21151a68c2548116c941471409a6918da6c390c6d845c808) R79 8 4 1 5 (by decide) p80_4 u80 (by decide)
theorem frob80 : FrobClaim 5 F 80 R80 :=
  powerStepAt 5 F R79 R80 79 80 (by decide) frob79 p80_5
def R81 : Digits := (encodedSized 8 4 95 0xdb6d37244d070971b90010b6d34d368b0a40616c04818d90c345029145880925440a310)
theorem u81 : PowerClaim 5 F R80 1 R80 := powOneStep 5 _ _
def r81_2 : Digits := (encodedSized 8 4 95 0xe006424b4cb84c42251a0d83123112832e104c71825024384988b31b7033182ca2e2712)
theorem p81_2 : PowerClaim 5 F R80 2 r81_2 := by
  exact mulStep 5 F R80 R80 r81_2 (encodedSized 8 4 94 0xb49322345b12345b2a208290b70a6242482916dc26104941a61112211c8808d23114a4) R80 8 1 1 2 (by decide) u81 u81 (by decide)
def r81_4 : Digits := (encodedSized 8 4 94 0x210410410da4136e202322151801360c2d985b21a31a22411a7020230d950a88a611902)
theorem p81_4 : PowerClaim 5 F R80 4 r81_4 := by
  exact mulStep 5 F r81_2 r81_2 r81_4 (encodedSized 8 4 94 0x248824885094804892c161b4cc2512132da48451a4e14e11136182096e02224c265c60c) R80 8 2 2 4 (by decide) p81_2 p81_2 (by decide)
theorem p81_5 : PowerClaim 5 F R80 5 R81 := by
  exact mulStep 5 F r81_4 R80 R81 (encodedSized 8 4 93 0x160970a0032408244dc2a45127220116e20012128d37083136444d40e42586002cc212) R80 8 4 1 5 (by decide) p81_4 u81 (by decide)
theorem frob81 : FrobClaim 5 F 81 R81 :=
  powerStepAt 5 F R80 R81 80 81 (by decide) frob80 p81_5
def R82 : Digits := (encodedSized 8 4 94 0x1990b49131120951845a04b1106992148db01880445c45011981060c8915009206e3409)
theorem u82 : PowerClaim 5 F R81 1 R81 := powOneStep 5 _ _
def r82_2 : Digits := (encodedSized 8 4 95 0x5a90160308072285310c1220800a04547238890024086d991b7126d150825348c0d871c)
theorem p82_2 : PowerClaim 5 F R81 2 r82_2 := by
  exact mulStep 5 F R81 R81 r82_2 (encodedSized 8 4 94 0x230440c100070005411b4e24da26025151045969c31885484891b80a6c809125011a722) R81 8 1 1 2 (by decide) u82 u82 (by decide)
def r82_4 : Digits := (encodedSized 8 4 95 0x11b8e46084a384c09a71b1194580c48e17248e24144034917138dc0188206c8649894840)
theorem p82_4 : PowerClaim 5 F R81 4 r82_4 := by
  exact mulStep 5 F r82_2 r82_2 r82_4 (encodedSized 8 4 94 0x90c40a25188a00222c222289962400930b65c65268a69c60209391202228260050871a) R81 8 2 2 4 (by decide) p82_2 p82_2 (by decide)
theorem p82_5 : PowerClaim 5 F R81 5 R82 := by
  exact mulStep 5 F r82_4 R81 R82 (encodedSized 8 4 94 0x1184b62390b8580a229088450929c0da9204026d101969450009c8e301c4485208c845b) R81 8 4 1 5 (by decide) p82_4 u82 (by decide)
theorem frob82 : FrobClaim 5 F 82 R82 :=
  powerStepAt 5 F R81 R82 81 82 (by decide) frob81 p82_5
def R83 : Digits := (encodedSized 8 4 95 0x5c65c41341309a20c01b45b6c271985c10161906460369a2a384172168820a114221608)
theorem u83 : PowerClaim 5 F R82 1 R82 := powOneStep 5 _ _
def r83_2 : Digits := (encodedSized 8 4 95 0xc06d26e32c021892284b3192a14422184590426db41041b8614c10592c80d341885c521)
theorem p83_2 : PowerClaim 5 F R82 2 r83_2 := by
  exact mulStep 5 F R82 R82 r83_2 (encodedSized 8 4 92 0x85b92484c7140986da50a0e34422a385241c0202942d92e248c099324903698202308) R82 8 1 1 2 (by decide) u83 u83 (by decide)
def r83_4 : Digits := (encodedSized 8 4 95 0x438949188926c18e105c08171491b6ca1033241094488a188810832190b318903893824)
theorem p83_4 : PowerClaim 5 F R82 4 r83_4 := by
  exact mulStep 5 F r83_2 r83_2 r83_4 (encodedSized 8 4 94 0x2068c2dc60b09884844028121200c60950122481965c4498884142848e445b10b11c65c) R82 8 2 2 4 (by decide) p83_2 p83_2 (by decide)
theorem p83_5 : PowerClaim 5 F R82 5 R83 := by
  exact mulStep 5 F r83_4 R82 R83 (encodedSized 8 4 93 0x33218014434642910534d188c0646482a19208602588410d30024c40412824418ca523) R82 8 4 1 5 (by decide) p83_4 u83 (by decide)
theorem frob83 : FrobClaim 5 F 83 R83 :=
  powerStepAt 5 F R82 R83 82 83 (by decide) frob82 p83_5
def R84 : Digits := (encodedSized 8 4 95 0x8c08b8626a150c9082598840d940b81c45068b4230db45889988344349170a05064a623)
theorem u84 : PowerClaim 5 F R83 1 R83 := powOneStep 5 _ _
def r84_2 : Digits := (encodedSized 8 4 95 0x1208dc72204240b2991081244a148951204b0848d125a20a68065b4626920492c390c4e2)
theorem p84_2 : PowerClaim 5 F R83 2 r84_2 := by
  exact mulStep 5 F R83 R83 r84_2 (encodedSized 8 4 94 0x98dc5208404006934d92232992002622046127024c36880628106d251221231404a4d1) R83 8 1 1 2 (by decide) u84 u84 (by decide)
def r84_4 : Digits := (encodedSized 8 4 95 0xd144486028924b88a6da25c8c80214446a301b88425940431a88928028c2c84a38588c3)
theorem p84_4 : PowerClaim 5 F R83 4 r84_4 := by
  exact mulStep 5 F r84_2 r84_2 r84_4 (encodedSized 8 4 94 0xa69110125b2042208899138482a48944d48884942218128136dc0434d84e3491698912) R83 8 2 2 4 (by decide) p84_2 p84_2 (by decide)
theorem p84_5 : PowerClaim 5 F R83 5 R84 := by
  exact mulStep 5 F r84_4 R83 R84 (encodedSized 8 4 94 0x190828237246436d36c40120d185125105c2108c451122441124b81471280112388c4dc) R83 8 4 1 5 (by decide) p84_4 u84 (by decide)
theorem frob84 : FrobClaim 5 F 84 R84 :=
  powerStepAt 5 F R83 R84 83 84 (by decide) frob83 p84_5
def R85 : Digits := (encodedSized 8 4 95 0x11924960a8c84114a24630da8437134c28e049a80149321b89b40a65441c68a703404721)
theorem u85 : PowerClaim 5 F R84 1 R84 := powOneStep 5 _ _
def r85_2 : Digits := (encodedSized 8 4 95 0xe02c380064990a30430021110c6a148a72068864a41340c81c64a30128a70a7096602c4)
theorem p85_2 : PowerClaim 5 F R84 2 r85_2 := by
  exact mulStep 5 F R84 R84 r85_2 (encodedSized 8 4 94 0x2400051230060a49b45850b8c25080223200198802100ca28408a4894a430909a650058) R84 8 1 1 2 (by decide) u85 u85 (by decide)
def r85_4 : Digits := (encodedSized 8 4 95 0x4a8c902065061148c3208040618542a18835104e08224008d94010dc9137018a149c0e4)
theorem p85_4 : PowerClaim 5 F R84 4 r85_4 := by
  exact mulStep 5 F r85_2 r85_2 r85_4 (encodedSized 8 4 94 0x248c132220c40908105828142069b65c32051470b2814d472492249c6e44d3284861614) R84 8 2 2 4 (by decide) p85_2 p85_2 (by decide)
theorem p85_5 : PowerClaim 5 F R84 5 R85 := by
  exact mulStep 5 F r85_4 R84 R85 (encodedSized 8 4 94 0x136800ca24369c8192c94ca9134d10806dc10345c40b86400446488880271c44491845a) R84 8 4 1 5 (by decide) p85_4 u85 (by decide)
theorem frob85 : FrobClaim 5 F 85 R85 :=
  powerStepAt 5 F R84 R85 84 85 (by decide) frob84 p85_5
def R86 : Digits := (encodedSized 8 4 95 0x446982d809c10861401c1236c948c4423234d14dc0d92c120460a0182da102842512318)
theorem u86 : PowerClaim 5 F R85 1 R85 := powOneStep 5 _ _
def r86_2 : Digits := (encodedSized 8 4 95 0x4869a0dc0044823230c869c4592904c421b45c5194d14896c00236012c831000a48181c)
theorem p86_2 : PowerClaim 5 F R85 2 r86_2 := by
  exact mulStep 5 F R85 R85 r86_2 (encodedSized 8 4 94 0xc8c31204c968029a20a0e48d430150952350384851c4a05102a350425420b89c89b244) R85 8 1 1 2 (by decide) u86 u86 (by decide)
def r86_4 : Digits := (encodedSized 8 4 95 0x8028120c2d090b70c7182d120a8500812095194602114608d10e1884262103301219101)
theorem p86_4 : PowerClaim 5 F R85 4 r86_4 := by
  exact mulStep 5 F r86_2 r86_2 r86_4 (encodedSized 8 4 94 0xa6498636522e18640ca50224910c4224ca62170161880309c25365c85b2044a1503018) R85 8 2 2 4 (by decide) p86_2 p86_2 (by decide)
theorem p86_5 : PowerClaim 5 F R85 5 R86 := by
  exact mulStep 5 F r86_4 R85 R86 (encodedSized 8 4 94 0x196623114cc0808c88888136d452041c2626230096c36c250270444c65b2a260831a892) R85 8 4 1 5 (by decide) p86_4 u86 (by decide)
theorem frob86 : FrobClaim 5 F 86 R86 :=
  powerStepAt 5 F R85 R86 85 86 (by decide) frob85 p86_5
def R87 : Digits := (encodedSized 8 4 91 0xa420345b6010438043232599117217237048105005221096cc42030350b05300950b)
theorem u87 : PowerClaim 5 F R86 1 R86 := powOneStep 5 _ _
def r87_2 : Digits := (encodedSized 8 4 95 0x4c21946300b0148a24c840c90090b8d191485b69c28a85191161c7088c904441861a24a)
theorem p87_2 : PowerClaim 5 F R86 2 r87_2 := by
  exact mulStep 5 F R86 R86 r87_2 (encodedSized 8 4 94 0x809c2d42410d86da4142002c400b9026c331a0048d40602215202838448538640408d9) R86 8 1 1 2 (by decide) u87 u87 (by decide)
def r87_4 : Digits := (encodedSized 8 4 95 0x886d841109022181081c8580112822190807006930cb0216a16a488430270168c0a3019)
theorem p87_4 : PowerClaim 5 F R86 4 r87_4 := by
  exact mulStep 5 F r87_2 r87_2 r87_4 (encodedSized 8 4 94 0xa2010623017132136da88b6988cb0d42521198e385209c0c924c6e45048c9098492691) R86 8 2 2 4 (by decide) p87_2 p87_2 (by decide)
theorem p87_5 : PowerClaim 5 F R86 5 R87 := by
  exact mulStep 5 F r87_4 R86 R87 (encodedSized 8 4 94 0x1148a05c6a485a28301360c3234da11a4112e265a6e44e32016548549084602910a0664) R86 8 4 1 5 (by decide) p87_4 u87 (by decide)
theorem frob87 : FrobClaim 5 F 87 R87 :=
  powerStepAt 5 F R86 R87 86 87 (by decide) frob86 p87_5
def R88 : Digits := (encodedSized 8 4 94 0xc4d348221349871a06304211b04a0a16db71980971965149a70a70084b6db65c60c112)
theorem u88 : PowerClaim 5 F R87 1 R87 := powOneStep 5 _ _
def r88_2 : Digits := (encodedSized 8 4 95 0x5c31b7190020094c324990030a4c08892594596d391284b31861b6e20987126a2310421)
theorem p88_2 : PowerClaim 5 F R87 2 r88_2 := by
  exact mulStep 5 F R87 R87 r88_2 (encodedSized 8 4 86 0x210902082912d260a00c4142e40046dc65032300385a1236db4c44d421b8422a1) R87 8 1 1 2 (by decide) u88 u88 (by decide)
def r88_4 : Digits := (encodedSized 8 4 95 0xe48421182644cb92380b31b5208d851491a4d970132405b7032142418428486d8801692)
theorem p88_4 : PowerClaim 5 F R87 4 r88_4 := by
  exact mulStep 5 F r88_2 r88_2 r88_4 (encodedSized 8 4 94 0x99130835218986a012321400049c06305c84984991c2988cb64846450c890922441513) R87 8 2 2 4 (by decide) p88_2 p88_2 (by decide)
theorem p88_5 : PowerClaim 5 F R87 5 R88 := by
  exact mulStep 5 F r88_4 R87 R88 (encodedSized 8 4 90 0x871030069322209b4830112e39209106226dc0108106610e410b8cc41191c290213) R87 8 4 1 5 (by decide) p88_4 u88 (by decide)
theorem frob88 : FrobClaim 5 F 88 R88 :=
  powerStepAt 5 F R87 R88 87 88 (by decide) frob87 p88_5
def R89 : Digits := (encodedSized 8 4 95 0x802910634e48496da51120444065829328c10046031822269c2a14488124445218d3303)
theorem u89 : PowerClaim 5 F R88 1 R88 := powOneStep 5 _ _
def r89_2 : Digits := (encodedSized 8 4 95 0x5170b7102882440d40998816a04628492026542e34c011460325a8a390b2c990b6e18ca)
theorem p89_2 : PowerClaim 5 F R88 2 r89_2 := by
  exact mulStep 5 F R88 R88 r89_2 (encodedSized 8 4 92 0x2d44d16912846582e21016532c09090d241981301c04c9104e12606c13080249010a4) R88 8 1 1 2 (by decide) u89 u89 (by decide)
def r89_4 : Digits := (encodedSized 8 4 95 0x12382184a31251a5110004d120230485969b2412c03232916cc51444c4c20dc41488a21a)
theorem p89_4 : PowerClaim 5 F R88 4 r89_4 := by
  exact mulStep 5 F r89_2 r89_2 r89_4 (encodedSized 8 4 94 0xc7223228c38c122000829964890888c51271b04401488c62468b3196196918240ca914) R88 8 2 2 4 (by decide) p89_2 p89_2 (by decide)
theorem p89_5 : PowerClaim 5 F R88 5 R89 := by
  exact mulStep 5 F r89_4 R88 R89 (encodedSized 8 4 93 0x40042110d951c52044a60405221b00120385c91a42105265c6c300469a714451259102) R88 8 4 1 5 (by decide) p89_4 u89 (by decide)
theorem frob89 : FrobClaim 5 F 89 R89 :=
  powerStepAt 5 F R88 R89 88 89 (by decide) frob88 p89_5
def R90 : Digits := (encodedSized 8 4 94 0x197234e264a90971345c80151a20c6d06501130841104c100470024024b68b51129008b)
theorem u90 : PowerClaim 5 F R89 1 R89 := powOneStep 5 _ _
def r90_2 : Digits := (encodedSized 8 4 95 0xd46c06ca20022360a4a409b3090ca2e431a8db0488822016a46ca2844490c86132226e3)
theorem p90_2 : PowerClaim 5 F R89 2 r90_2 := by
  exact mulStep 5 F R89 R89 r90_2 (encodedSized 8 4 94 0x206ca2236a04d245331084a8628502444d080244904a4636192a18c94c152031c321852) R89 8 1 1 2 (by decide) u90 u90 (by decide)
def r90_4 : Digits := (encodedSized 8 4 95 0x11808465349a6d20124c422245a08368a6914492423118230138db0808086a44639102c0)
theorem p90_4 : PowerClaim 5 F R89 4 r90_4 := by
  exact mulStep 5 F r90_2 r90_2 r90_4 (encodedSized 8 4 94 0x222928432910803234c02d388b4cc40162471a8c431c09380101b2048125248842a18db) R89 8 2 2 4 (by decide) p90_2 p90_2 (by decide)
theorem p90_5 : PowerClaim 5 F R89 5 R90 := by
  exact mulStep 5 F r90_4 R89 R90 (encodedSized 8 4 94 0x1931170b85c25448c5134c27183194dc05902026332225881a24170c88491a51161109c) R89 8 4 1 5 (by decide) p90_4 u90 (by decide)
theorem frob90 : FrobClaim 5 F 90 R90 :=
  powerStepAt 5 F R89 R90 89 90 (by decide) frob89 p90_5
def R91 : Digits := (encodedSized 8 4 95 0x8431091925940a5102228d164070b68b8028c16426842590580024c1641681003864324)
theorem u91 : PowerClaim 5 F R90 1 R90 := powOneStep 5 _ _
def r91_2 : Digits := (encodedSized 8 4 95 0x10a44c10b22344981406389c6d48a331848a2e30804a02a00445239229020e280a41949b)
theorem p91_2 : PowerClaim 5 F R90 2 r91_2 := by
  exact mulStep 5 F R90 R90 r91_2 (encodedSized 8 4 92 0x85169a84405a30a61341408341a2242138580416d171a52444220868c84886492104a) R90 8 1 1 2 (by decide) u91 u91 (by decide)
def r91_4 : Digits := (encodedSized 8 4 94 0xc29b0506d289c84c6596cb2e42e200825b45848a6616518e26c1918092858691309651)
theorem p91_4 : PowerClaim 5 F R90 4 r91_4 := by
  exact mulStep 5 F r91_2 r91_2 r91_4 (encodedSized 8 4 94 0xb88090c44450c21900124b4616887239240c26c949a4c16438cb4498a385140840b691) R90 8 2 2 4 (by decide) p91_2 p91_2 (by decide)
theorem p91_5 : PowerClaim 5 F R90 5 R91 := by
  exact mulStep 5 F r91_4 R90 R91 (encodedSized 8 4 92 0x6ca61b82244211c90b8c052010420044a21491000231268a89c0646808c201870388b) R90 8 4 1 5 (by decide) p91_4 u91 (by decide)
theorem frob91 : FrobClaim 5 F 91 R91 :=
  powerStepAt 5 F R90 R91 90 91 (by decide) frob90 p91_5
def R92 : Digits := (encodedSized 8 4 95 0x8166129291b4a428129269364b0110db0921001040980888528943228590c185828a649)
theorem u92 : PowerClaim 5 F R91 1 R91 := powOneStep 5 _ _
def r92_2 : Digits := (encodedSized 8 4 95 0x11302109844b6cb10404151b8d069b2e40516238216538c08da51a8640c268490871904a)
theorem p92_2 : PowerClaim 5 F R91 2 r92_2 := by
  exact mulStep 5 F R91 R91 r92_2 (encodedSized 8 4 94 0x208d18204d24243139139036d321c6640c945161932081331c6134d390a82231165b013) R91 8 1 1 2 (by decide) u92 u92 (by decide)
def r92_4 : Digits := (encodedSized 8 4 95 0xd980330c6218c12400a28504d90430442e41100dc2c17026048e26c48586922d1600811)
theorem p92_4 : PowerClaim 5 F R91 4 r92_4 := by
  exact mulStep 5 F r92_2 r92_2 r92_4 (encodedSized 8 4 94 0x90186a16a36c08196122da8048d851b0d811008091121988b2d02c30002d86644202a1) R91 8 2 2 4 (by decide) p92_2 p92_2 (by decide)
theorem p92_5 : PowerClaim 5 F R91 5 R92 := by
  exact mulStep 5 F r92_4 R91 R92 (encodedSized 8 4 94 0x92414d381025c45185426262064c0c04630c92496498940a202270371a498244088111) R91 8 4 1 5 (by decide) p92_4 u92 (by decide)
theorem frob92 : FrobClaim 5 F 92 R92 :=
  powerStepAt 5 F R91 R92 91 92 (by decide) frob91 p92_5
def R93 : Digits := (encodedSized 8 4 95 0xd10014486538620986db62269b40810c4c151050c42291c1206cb30b004812518664224)
theorem u93 : PowerClaim 5 F R92 1 R92 := powOneStep 5 _ _
def r93_2 : Digits := (encodedSized 8 4 94 0x204920c83242d971a3126030914212920401222028a131a80b4934e24082db62401450b)
theorem p93_2 : PowerClaim 5 F R92 2 r93_2 := by
  exact mulStep 5 F R92 R92 r93_2 (encodedSized 8 4 94 0x2044925971b8d10188d084190224a40481b1146626c405c0ca0216534602530cb301611) R92 8 1 1 2 (by decide) u93 u93 (by decide)
def r93_4 : Digits := (encodedSized 8 4 95 0x1146034540508d90da4d00413008da0c10013230d966221a1114916c84202248db52080c)
theorem p93_4 : PowerClaim 5 F R92 4 r93_4 := by
  exact mulStep 5 F r93_2 r93_2 r93_4 (encodedSized 8 4 92 0x21a86080141a0014a484924c40065189b8d028c6e32da4103142d148c12025069b400) R92 8 2 2 4 (by decide) p93_2 p93_2 (by decide)
theorem p93_5 : PowerClaim 5 F R92 5 R93 := by
  exact mulStep 5 F r93_4 R92 R93 (encodedSized 8 4 94 0x1c65824441300261b28a4d825231341a91129a4036080948ca6029224a490c923459210) R92 8 4 1 5 (by decide) p93_4 u93 (by decide)
theorem frob93 : FrobClaim 5 F 93 R93 :=
  powerStepAt 5 F R92 R93 92 93 (by decide) frob92 p93_5
def R94 : Digits := (encodedSized 8 4 95 0xd000865982424a2d261450025840b60885490425365409a4002c30d988890c8d0910508)
theorem u94 : PowerClaim 5 F R93 1 R93 := powOneStep 5 _ _
def r94_2 : Digits := (encodedSized 8 4 95 0x1206180dc5216242a205921b2834803046e161010982202305950111044b6d3040913519)
theorem p94_2 : PowerClaim 5 F R93 2 r94_2 := by
  exact mulStep 5 F R93 R93 r94_2 (encodedSized 8 4 94 0x2268b2832ca60c4510ca0a044460c04b0016d188921268b8598828516122210a3893718) R93 8 1 1 2 (by decide) u94 u94 (by decide)
def r94_4 : Digits := (encodedSized 8 4 95 0x508947041238a300084864a8da6a18402094a12a10a22c81026026a4850308281000221)
theorem p94_4 : PowerClaim 5 F R93 4 r94_4 := by
  exact mulStep 5 F r94_2 r94_2 r94_4 (encodedSized 8 4 94 0xa7018c340041a8d271c30371c2a28d38800c20cc88a4610910508406a36906c3884520) R93 8 2 2 4 (by decide) p94_2 p94_2 (by decide)
theorem p94_5 : PowerClaim 5 F R93 5 R94 := by
  exact mulStep 5 F r94_4 R93 R94 (encodedSized 8 4 94 0x1b2d80c262151a0225233147238618cb6112214a425342449c50308910260142408461b) R93 8 4 1 5 (by decide) p94_4 u94 (by decide)
theorem frob94 : FrobClaim 5 F 94 R94 :=
  powerStepAt 5 F R93 R94 93 94 (by decide) frob93 p94_5
def R95 : Digits := (Digits.leaf [0, 1])
theorem u95 : PowerClaim 5 F R94 1 R94 := powOneStep 5 _ _
def r95_2 : Digits := (encodedSized 8 4 95 0x6242490388c30a30410428244c6046848c071a8a341c6486123014c38d32c920c662463)
theorem p95_2 : PowerClaim 5 F R94 2 r95_2 := by
  exact mulStep 5 F R94 R94 r95_2 (encodedSized 8 4 94 0x224d82d485191c0046132c08a124c0098596d90606c82cb65229368084321c25c84b8d4) R94 8 1 1 2 (by decide) u95 u95 (by decide)
def r95_4 : Digits := (encodedSized 8 4 95 0xc225326010991c46331364a24b69c8837002c43185048632194438915199045246d220a)
theorem p95_4 : PowerClaim 5 F R94 4 r95_4 := by
  exact mulStep 5 F r95_2 r95_2 r95_4 (encodedSized 8 4 94 0xb48105188044140a4a04ca25c6920a36189120c365009b6e180246368385849c2e268c) R94 8 2 2 4 (by decide) p95_2 p95_2 (by decide)
theorem p95_5 : PowerClaim 5 F R94 5 R95 := by
  exact mulStep 5 F r95_4 R94 R95 (encodedSized 8 4 94 0x218cc4ca6d12e450890b12188468305a62409806481b6948c10e35190e30db6d26510d0) R94 8 4 1 5 (by decide) p95_4 u95 (by decide)
theorem frob95 : FrobClaim 5 F 95 R95 :=
  powerStepAt 5 F R94 R95 94 95 (by decide) frob94 p95_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 4 95 0xc24530612d43000014a49232c420984c8604614c304472121c0a18926da0820938902e0) (Digits.leaf [3, 0, 3, 0, 3]) (encoded 8 4 0x1229240c21228c3a5b13082042102890a8840924a2cbb14254a548184084238943024dc042) (encoded 4 4 0x88804010010000000000002100000000000) frob1 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 5 F 5 := by
  refine ⟨coprimeStep 5 5 F R5 (encodedSized 8 4 95 0x8968a29a2222e00114043204e32934428546594a402305849444c6a16838d49098d0053) (encodedSized 8 4 95 0xa172345c8a331911431c1242082604130135118a224b0246cc4a06a224a06169c20c694) (encoded 8 4 0x2025171301084a45a7232992a32894e270045c4ca00c08a45012351c01382105941909a) (encoded 16 5 0x1000000000000000000001020020010000200001005000030000000000500000000000300000000000000000000000000003000000010209000000400001003001000000000000000001001000000030000000000100000000020011000) (encoded 16 5 0x2003423322258864687644010420360992008aa10100032405024db89e304a65022352a00f90a1d48a7483749c201cf5bcba00884222010102120bb0039b083003053b417476295495b70270436552105022646474043a22452001000011) frob5 (by decide) (by decide)⟩
theorem coprime19 : FrobCoprime 5 F 19 := by
  refine ⟨coprimeStep 5 19 F R19 (encodedSized 8 4 95 0x1042a340430904145c01970046372021c8a22520529235104144434046d8721850702818) (encodedSized 8 4 95 0x9308b0183006cc49849485c8cb89c2514a13184c308c4e02da4836d948888288a6902da) (encoded 8 4 0x1b30229b2828c140c0c444b25b4180894db45b88340c85b71071124441c0914610d4913) (encoded 16 5 0x3010001420302291440238702344040032000001010000050120000000000020508000230030000012003109004108010535600020080480060000100004505528c957830b27d5a9366c8882bf62657400430190763135666547543302) (encoded 16 5 0x1120103010001000000000000010000105200a2655040323650800742a643185101020154007600213600370060470010103000014104003009c0205003013006000000000010000000000000000000000031003000000000000000000000) frob19 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 95 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 95 (by decide) (by decide) (by decide) R95 frob95 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 47 at hle
  change d ∣ 95 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he19 : d = 19
  · subst d; exact coprime19
  interval_cases d <;> norm_num at *
end Factor228
