import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor10
def F : Digits := (encodedSized 4 2 18 0x561511022)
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
def R3 : Digits := (encodedSized 4 2 17 0x18a16051a)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 4 1 16 0xa8199066)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf [2, 1]) R2 5 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf [2, 2, 2, 1, 2, 0, 0, 2]) R2 5 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 2 17 0x11241a105)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 2 17 0x262450091)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 1 16 0x425a5624) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 1 16 0x8a69885a) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 2 17 0x121958a61)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 2 17 0x29aa299aa)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 1 16 0x6894a681) R4 6 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 1 16 0x8645596a) R4 6 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 2 17 0x161195060)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 2 17 0x2a2014124)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 1 16 0x65062426) R5 6 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 1 16 0x86906808) R5 6 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 2 17 0x1a444514a)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 2 17 0x162456116)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 1 16 0x510aa1a6) R6 6 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 1 16 0x515a554a) R6 6 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 2 17 0x225198161)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 2 17 0x165695914)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 1 16 0x4522451a) R7 6 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 1 16 0x61002145) R7 6 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 2 17 0x2a5960a46)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 2 17 0x126251182)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 1 16 0x69404811) R8 6 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 1 16 0x911058a4) R8 6 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 2 17 0x1584268a8)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 2 17 0x2a666a456)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 1 16 0x56501421) R9 6 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 1 16 0x56284086) R9 6 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 2 17 0x19a65a444)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 2 17 0x205a85688)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 1 16 0x561a5468) R10 6 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 1 16 0x816212a4) R10 6 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 2 17 0x29401808a)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 2 17 0x148501448)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 1 16 0x4958aaa8) R11 6 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 1 16 0x6116812a) R11 6 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 2 17 0x252425a94)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 1 16 0x896645a2)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 1 16 0x525a5a85) R12 6 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 1 15 0x12426592) R12 6 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 2 17 0x2100144a5)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 2 17 0x14a102520)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 1 16 0x46061550) R13 6 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 1 16 0x99009095) R13 6 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 2 17 0x269220a12)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 2 17 0x11a4a9061)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 1 16 0x65588544) R14 6 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 1 16 0x926409a9) R14 6 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 2 17 0x242090824)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 2 17 0x142229610)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 1 16 0x4a999912) R15 6 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 1 16 0x9226a584) R15 6 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (Digits.leaf [0, 1])
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 2 17 0x1a85a0944)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 1 16 0x415491a4) R16 6 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 1 16 0x85a80024) R16 6 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 1 15 0x16248044) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 4 1 0x48510100) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 17 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 17 (by decide) (by decide) (by decide) R17 frob17 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 8 at hle
  change d ∣ 17 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor10

namespace Factor11
def F : Digits := (encodedSized 2 2 30 0x3800383b)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 2 F 0 R0 := rootStep 2 _
def R1 : Digits := (Digits.leaf [0, 0, 1])
theorem frob1 : FrobClaim 2 F 1 R1 :=
  squareStep F R0 R1 (Digits.leaf []) 5 0 1 (by decide) frob0 (by decide)
def R2 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem frob2 : FrobClaim 2 F 2 R2 :=
  squareStep F R1 R2 (Digits.leaf []) 5 1 2 (by decide) frob1 (by decide)
def R3 : Digits := (encodedSized 2 1 9 0x100)
theorem frob3 : FrobClaim 2 F 3 R3 :=
  squareStep F R2 R3 (Digits.leaf []) 5 2 3 (by decide) frob2 (by decide)
def R4 : Digits := (encodedSized 2 2 17 0x10000)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf []) 5 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 2 29 0x1801190f)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (Digits.leaf [1, 0, 1, 1]) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 26 0x36db5b7)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 28 0xedb636e) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 29 0x1c1dddd8)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 22 0x3b8383) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 29 0x13515140)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 28 0xe000000) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 28 0xa83bb8f)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 28 0xd8d6d8d) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 28 0xcac4cb8)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 26 0x3580363) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 24 0xcac540)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 26 0x3b58000) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 17 0x18a80)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 18 0x3b580) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 29 0x10451142)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (Digits.leaf [0, 1, 1, 1]) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 29 0x1eda0fab)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 28 0xdb60d6d) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 29 0x164be2e5)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 28 0xe356d60) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 27 0x6a98d39)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 28 0xd5bb8d8) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 29 0x19736a04)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 24 0xeeee3b) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 26 0x26f4bd2)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 28 0xed6358e) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 23 0x5a5fa4)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 22 0x363560) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 2 17 0x17e90)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 1 16 0xd580) 6 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 2 28 0xd55580f)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (Digits.leaf [1, 0, 1, 1]) 6 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 2 29 0x1dddc018)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 26 0x3bbb803) 6 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 29 0x13435002)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 2 28 0xe0e000e) 6 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 2 28 0xb87b90b)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 28 0xd8d600d) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 2 29 0x15afdfa7)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 2 26 0x355b56e) 6 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 2 28 0xaf0e79a)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 28 0xd63558d) 6 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 2 24 0xed60ec)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 2 26 0x358e358) 6 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 2 17 0x1c1d8)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 2 18 0x383b8) 6 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (Digits.leaf [0, 1])
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (Digits.leaf [0, 1, 1, 1]) 6 28 29 (by decide) frob28 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 28 0xbfff40b) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x7ffc004) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 29 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 29 (by decide) (by decide) (by decide) R29 frob29 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 14 at hle
  change d ∣ 29 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor11

namespace Factor12
def F : Digits := (encodedSized 2 2 31 0x60006067)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 2 F 0 R0 := rootStep 2 _
def R1 : Digits := (Digits.leaf [0, 0, 1])
theorem frob1 : FrobClaim 2 F 1 R1 :=
  squareStep F R0 R1 (Digits.leaf []) 5 0 1 (by decide) frob0 (by decide)
def R2 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem frob2 : FrobClaim 2 F 2 R2 :=
  squareStep F R1 R2 (Digits.leaf []) 5 1 2 (by decide) frob1 (by decide)
def R3 : Digits := (encodedSized 2 1 9 0x100)
theorem frob3 : FrobClaim 2 F 3 R3 :=
  squareStep F R2 R3 (Digits.leaf []) 5 2 3 (by decide) frob2 (by decide)
def R4 : Digits := (encodedSized 2 2 17 0x10000)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf []) 5 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 2 30 0x20012135)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (Digits.leaf [1, 1, 1]) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 30 0x3fffc03e)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 29 0x1fffe019) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 29 0x1999801c)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 29 0x19998018) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 29 0x13534002)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 27 0x6060006) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 30 0x32a7a131)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 27 0x7e78007) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 28 0x90e479b)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 29 0x181e079e) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 29 0x14e81537)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 25 0x1f80066) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 29 0x1291d8c7)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 27 0x7819986) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 26 0x2a1abb5)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 27 0x7e1ffe0) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 30 0x245e3f84)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 21 0x1e1fe7) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 30 0x3e815277)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 29 0x1f806601) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 30 0x2ccb69f2)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 29 0x199e1981) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 30 0x2b7f050b)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 29 0x1e7e6079) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 28 0xe5d7d65)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 29 0x1e187860) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 29 0x149bc6e3)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 25 0x19f87e6) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 2 29 0x1685fb25)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 27 0x781fe60) 6 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 2 29 0x16da17b1)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 2 27 0x79e07e0) 6 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 2 30 0x33cf0f0e)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 27 0x79e7e79) 6 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 29 0x1819999c)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 2 29 0x18199998) 6 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 2 29 0x13414150)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 27 0x6000000) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 2 30 0x33a3a395)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 2 27 0x7e787e7) 6 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 2 30 0x280ccc3e)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 29 0x1819f819) 6 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 2 28 0xe400fce)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 2 29 0x1e001f9e) 6 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 2 24 0xcfc0ce)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 2 25 0x19f819e) 6 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 2 17 0x1819c)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 2 17 0x18198) 6 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (Digits.leaf [0, 1])
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (Digits.leaf [0, 1, 1]) 6 29 30 (by decide) frob29 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 29 0x10001011) (Digits.leaf [1]) (Digits.leaf [1]) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 27 0x6db6b6b) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0xdb69690) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 30 0x318337bd) (encoded 2 0 0x85) (encoded 2 0 0x85) (encoded 2 2 0x3060c00) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 2 30 0x20012137) (encodedSized 2 2 29 0x1db6b06c) (encoded 2 2 0xb6dcb17) (encoded 4 3 0x1041040020001041000150040015) (encoded 4 3 0x1001104214005000004000) frob5 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 2 30 0x3fffc03c) (encodedSized 2 2 30 0x30003031) (encoded 2 2 0x1fffe01f) (encoded 2 2 0x7fffe07f) (Digits.leaf []) frob6 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 2 F 10 := by
  refine ⟨coprimeStep 2 10 F R10 (encodedSized 2 2 28 0x90e4799) (encodedSized 2 2 30 0x25c78d03) (encoded 2 2 0x7cffa4e) (encoded 4 3 0x5100000000004000400655005050) (encoded 4 3 0x10005505b90454001000100000) frob10 (by decide) (by decide)⟩
theorem coprime15 : FrobCoprime 2 F 15 := by
  refine ⟨coprimeStep 2 15 F R15 (encodedSized 2 2 30 0x3e815275) (encodedSized 2 2 28 0xc0fccfd) (encoded 2 2 0x7d67308) (Digits.leaf []) (encoded 4 3 0x1aaa41affe404a974295a510) frob15 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 30 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 30 (by decide) (by decide) (by decide) R30 frob30 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 15 at hle
  change d ∣ 30 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he10 : d = 10
  · subst d; exact coprime10
  by_cases he15 : d = 15
  · subst d; exact coprime15
  interval_cases d <;> norm_num at *
end Factor12
