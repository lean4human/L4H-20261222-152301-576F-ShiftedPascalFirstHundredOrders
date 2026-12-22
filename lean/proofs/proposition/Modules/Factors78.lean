import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor232
def F : Digits := (encodedSized 2 3 34 0x3858750bb)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 2 F 0 R0 := rootStep 2 _
def R1 : Digits := (Digits.leaf [0, 0, 1])
theorem frob1 : FrobClaim 2 F 1 R1 :=
  squareStep F R0 R1 (Digits.leaf []) 6 0 1 (by decide) frob0 (by decide)
def R2 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem frob2 : FrobClaim 2 F 2 R2 :=
  squareStep F R1 R2 (Digits.leaf []) 6 1 2 (by decide) frob1 (by decide)
def R3 : Digits := (encodedSized 2 1 9 0x100)
theorem frob3 : FrobClaim 2 F 3 R3 :=
  squareStep F R2 R3 (Digits.leaf []) 6 2 3 (by decide) frob2 (by decide)
def R4 : Digits := (encodedSized 2 2 17 0x10000)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf []) 6 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 3 33 0x100000000)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (Digits.leaf []) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 3 33 0x16bb9f094)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 32 0xda536a6c) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 32 0x989b2eda)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 32 0xd4aa03b6) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 32 0x995e0134)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 30 0x36782b50) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 33 0x1e9afc139)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 30 0x3678ca3f) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 32 0x873556fd)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 32 0xe23db0b4) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 31 0x446f7bde)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 30 0x369acf0d) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 33 0x1ef9f9518)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 28 0xda89d64) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 32 0xac641d64)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 32 0xe2337f7c) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 32 0x829f1159)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 30 0x35c6a81f) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 33 0x1ef1d8ca1)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 30 0x369785a0) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 33 0x12293f734)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 32 0xe23349eb) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 33 0x14ff7ac07)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 32 0xd93978c5) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 30 0x38ffb9a9)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 32 0xd7cee6b4) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 26 0x3bdd96c)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 26 0x385b2a3) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 33 0x1103caf26)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 18 0x38602) 6 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 33 0x1cb0f41d6)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 2 32 0xda893a8e) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 33 0x114a8d77b)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 32 0xe157a1ad) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 27 0x7b68dc0)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 2 32 0xda84a9fb) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 2 32 0xc072adbb)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 20 0xe2301) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 33 0x1c92f81fd)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 2 30 0x3b31e228) 6 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 2 29 0x198f88b2)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 32 0xe154cb89) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 33 0x16f4d283d)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 2 24 0xec2b4f) 6 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 33 0x1a11f41a8)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 2 32 0xd4a79e0f) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 33 0x13d3f5799)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 2 32 0xefae27ef) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 33 0x14d0f6764)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 2 32 0xd9db9c9b) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 33 0x15c5cdc5f)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 2 32 0xd7cdb74d) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 2 26 0x216898d)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 2 32 0xd7173308) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (Digits.leaf [0, 1])
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 2 18 0x36999) 6 32 33 (by decide) frob32 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 32 0xbe4167cb) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x78008f04) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 32 0x88634bda) (encoded 2 0 0x6b) (encoded 4 3 0x15154451455404116545) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime11 : FrobCoprime 2 F 11 := by
  refine ⟨coprimeStep 2 11 F R11 (encodedSized 2 2 31 0x446f7bdc) (encodedSized 2 3 33 0x18a3a3c7d) (encoded 2 2 0x2effcc43) (encoded 4 3 0x1515655555404010000000000000005) (encoded 4 3 0x1140450559866a5a5000) frob11 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 33 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 33 (by decide) (by decide) (by decide) R33 frob33 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 16 at hle
  change d ∣ 33 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he11 : d = 11
  · subst d; exact coprime11
  interval_cases d <;> norm_num at *
end Factor232

namespace Factor233
def F : Digits := (encodedSized 4 2 21 0x1102a5006a2)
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
def R3 : Digits := (encodedSized 4 2 18 0xa80115991)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 2 2 19 0x40000)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf []) R2 5 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf [1, 0, 0, 1, 0, 2, 0, 1]) R2 5 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 2 20 0xa854296a22)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 2 20 0x910809585a)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 1 15 0x1a225619) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 17 0x124605964) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 2 20 0x908a984464)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 2 20 0x82162a0462)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 2 19 0x1a09044421) R4 6 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 2 19 0x140948a096) R4 6 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 2 20 0x506168a5a2)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 2 20 0x4a9142201a)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 2 19 0x14a924515a) R5 6 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 2 19 0x2688004446) R5 6 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 2 19 0x2652058a48)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 2 20 0x9201906658)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 2 19 0x186821024a) R6 6 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 2 19 0x22a2414614) R6 6 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 2 20 0x88a0969659)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 2 19 0x105a965614)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 2 17 0x166818884) R7 6 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 2 17 0x249868899) R7 6 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 2 18 0x4584890a0)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 2 20 0xa465456810)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 2 19 0x11295a54aa) R8 6 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 2 19 0x1602414910) R8 6 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 2 20 0x8986265296)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 2 19 0x1155190492)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 1 15 0x1191a922) R9 6 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 1 16 0x46151a56) R9 6 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 2 19 0x1a8224889a)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 2 20 0x51506894a4)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 2 19 0x116052a692) R10 6 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 2 19 0x2821109582) R10 6 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 2 20 0x8646659916)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 2 20 0x9224866a00)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 2 17 0x15a169426) R11 6 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 2 18 0xa48445926) R11 6 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 2 19 0x1620626a4a)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 2 20 0x996a89a555)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 2 19 0x10a8a248a0) R12 6 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 2 19 0x1a88181a68) R12 6 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 2 17 0x104aa9921)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 2 20 0x4005050242)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 2 17 0x199a01255) R13 6 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 2 18 0x565550a28) R13 6 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 2 20 0x6228540046)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 2 20 0x961a659828)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 1 13 0x129a0aa) R14 6 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 1 16 0x988516aa) R14 6 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 2 19 0x2091212482)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 2 20 0x8665155408)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 2 19 0x1424095186) R15 6 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 2 19 0x264051496a) R15 6 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 2 19 0x15466655a8)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 2 20 0x6504569409)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 2 17 0x12a560988) R16 6 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 2 18 0x909280855) R16 6 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 2 19 0x1a0828a084)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 2 20 0x82a61824a0)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 2 17 0x1a991a210) R17 6 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 2 18 0xa24115004) R17 6 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 2 19 0x150904989a)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 2 18 0x429528065)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 2 17 0x154055485) R18 6 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 1 16 0x64a08256) R18 6 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (Digits.leaf [0, 1])
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 2 20 0xa2816aa408)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 2 17 0x1a26a2262) R19 6 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 2 18 0x98a906460) R19 6 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 2 20 0x4042648958) (Digits.leaf [1, 0, 1]) (encoded 2 1 0x4001) (encoded 4 1 0x4521000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 2 18 0x808110418) (encoded 4 0 0x2111) (encoded 4 2 0x1025645166601) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 3 F 4 := by
  refine ⟨coprimeStep 3 4 F R4 (encodedSized 4 2 20 0xa854296a2a) (encodedSized 4 2 20 0xa4a2254441) (encoded 4 2 0x1868128466) (encoded 4 1 0x4005aa1) (encoded 8 3 0x5329b21a45eaca882240010000000) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 3 F 5 := by
  refine ⟨coprimeStep 3 5 F R5 (encodedSized 4 2 20 0x908a984460) (encodedSized 4 2 20 0x6620860904) (encoded 4 2 0x2a2804aa21) (encoded 8 2 0x4176344126b6db081) (encoded 8 3 0x8210010242800000000000000000) frob5 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 3 F 10 := by
  refine ⟨coprimeStep 3 10 F R10 (encodedSized 4 2 20 0x8986265292) (encodedSized 4 2 20 0xa090246201) (encoded 4 2 0x1494a4a182) (encoded 4 2 0x1030898c45891) (encoded 4 3 0x15755068b48000000000) frob10 (by decide) (by decide)⟩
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
end Factor233

namespace Factor234
def F : Digits := (encodedSized 4 4 72 0x40a9109449890080151846608621621aa6aa)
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
def R4 : Digits := (encodedSized 4 4 70 0x562a4a1668016856969025296098248a264)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 2 3 55 0x40000000000000)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (Digits.leaf []) R3 7 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 1 11 0x101594) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 4 71 0x10902a9195580052a96946a5a12611449562)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 4 71 0x2855a1254a1aa9a891a11908a2012a288092)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 4 68 0x602142218026682a2aa5a5a512a5094a46) R4 8 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 4 69 0x25660684295122144a40a254652964a050a) R4 8 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 4 70 0x6985528621482204581695a8a94a482268a)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 4 71 0x2826502186585529251026640956a419180a)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 4 70 0x4119214694a659255589565a06565a09665) R5 8 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 4 70 0xa1502a4224a424505064640118a54909211) R5 8 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 4 71 0x24214654a860092a6818a856609a9605169a)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 4 71 0x1420a25985296a0154620002a80995012508)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 4 68 0x5961929a5811210591009aa16588851aa6) R6 8 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 4 69 0x110511542686689850065400aa8906604aa) R6 8 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 4 71 0x1214848591a22526225415618a0a21261810)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 4 71 0x18009565444406285a924a88469a98965892)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 4 70 0x54052965280a901152006491a1651964a11) R7 8 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 4 70 0xa8644014112814158a64a1a0528486a4992) R7 8 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 4 71 0x12995556260568a8a912a9466829a9985520)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 4 71 0x196109140224486a1094a486655462584614)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 4 70 0x444228641a8a408591854848054911a5184) R8 8 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 4 70 0x622912aaa1a81004a9158a68a8055656520) R8 8 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 4 71 0x2846488492222996118a1686152629a18a09)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 4 70 0x4982858611a986950805090104590811422)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 4 70 0x45500856464864956a812886a94a0814266) R9 8 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 4 69 0x1122011a55662458a161128965a11546245) R9 8 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 4 70 0x519142160686485a25a146a588540a42922)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 4 69 0x29a464a598409a1a06a0624826129505610)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 4 70 0x6598a401a699954904659a61a9945860512) R10 8 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 4 68 0x62862621a442492a949868262a90845916) R10 8 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 4 71 0x128526982606008429859621409051941468)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 4 70 0xa6a25294899551100251a220516291a9215)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 4 68 0x664515aa6962a9924014664aa191aaa454) R11 8 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 4 68 0x9228512009005916615695486559090459) R11 8 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 4 71 0x160266992680848102a22510a9258a1a0a42)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 4 71 0x22852864516a4aa4028410a65824916a959a)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 4 70 0x45aa401029a5a2a19522025000a16981a12) R12 8 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 4 70 0x801298955a80924a0aa95a5a9a196692162) R12 8 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 4 71 0x1605a59519aa881682498156a0a818910a51)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 4 68 0x68985a6006a8858a66a904a6940850288a)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 4 70 0x6981940061091150a15a980a56185945455) R13 8 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 4 67 0x1015a60a02a85aa829959298686a801128) R13 8 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 4 71 0x1922898a55901241119095a04999644656aa)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 4 71 0x21a258960489a080481a8221184116256109)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 4 70 0x69a218149aa44a2494a4a0a502924549528) R14 8 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 4 70 0xa88926985886a654aa8066599a280101159) R14 8 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 4 69 0x10a1019402626a2a8480a215580a4a494a0)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 4 71 0x289960110a81a29586aa141169a2480249a0)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 4 70 0x5115425846556255a9195121821508a999a) R15 8 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 4 70 0x8181899a1188884aa855685568a11090290) R15 8 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 4 70 0x448418199885202a1618811a621a1aa1104)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 4 70 0xa05694a5aa5484514a55a25aaa0589a2054)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 4 66 0x419650046848922640562a8292915a904) R16 8 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 4 67 0x2861511a4686162982666a414901009a64) R16 8 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 4 71 0x1408914558a0512928129606210251454014)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 4 70 0x892551a40282960160215a4902604a14694)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 4 68 0x481182a511a629921092898201894540a4) R17 8 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 4 68 0x85a6a9a9644102a5208220199a65a68aa4) R17 8 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 4 71 0x16585226440948882a09950668424085a464)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 4 71 0x26a68845125a5816205090618929568259a5)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 4 70 0x64582a016594298029a125808a54a540481) R18 8 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 4 70 0x81069220560a6688aa12929224214519940) R18 8 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 4 68 0x821054a855415926285805a858a10a6a58)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 4 71 0x2019184644454a8052191160aa41590a2865)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 4 70 0x681820869a8a21248506a9445aa9648a081) R19 8 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 4 70 0xa6a6aa88a6926864248018956aa0a611444) R19 8 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 4 71 0x18862520428554155aa869a9960500614986)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 4 71 0x146a15410059952222211160829198841299)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 3 64 0x4269aa82a0a6a4201009618644109655) R20 8 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 4 67 0x28628940696910105150559226198895a2) R20 8 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 4 71 0x1046801a28161529a28259a8506991515616)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 4 70 0x61060aa8296aa6008146164aa5910205460)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 4 70 0x5511022660425a0a16804418889021a5262) R21 8 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 4 69 0x15112961908849a2250a11a08aaa268a6aa) R21 8 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 4 71 0x21859180a004608a42a542606298a5995940)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 4 71 0x19a19694a89010aa5a051a894991a490a085)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 4 70 0x4242866a8a1220a2aa42009a40496424490) R22 8 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 4 70 0x64a945558a0950115021a22402024254959) R22 8 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 4 71 0x120464966645520491a625686a4958445a96)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 4 70 0x580a6864a065a282951288a1a250a408599)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 4 70 0x46841465912a562a0212294195811061a65) R23 8 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 4 69 0x2a00892a6a48024885a150049425860a90a) R23 8 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 4 71 0x185a5a11a69518661466154a894a42a59a5a)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 4 71 0x266a064642422652092141846492001a1624)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 4 70 0x448845968454a2a91a8a625a49258465286) R24 8 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 4 70 0x908580261458124565440a981489aa62aa6) R24 8 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 4 71 0x19a644860929240219088024566a60048194)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 4 71 0x2110a1811641640049229542921a9129969a)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 4 70 0x565486a98a2101942a91694642a89054969) R25 8 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 4 70 0x95928a48a16902a56699408848449400482) R25 8 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 4 71 0x1698a505050189489056a65a226566621619)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 4 71 0x122004248199652aa55266a88a6a8011550a)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 4 70 0x52916a19a545808008055546a605484a182) R26 8 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 4 70 0x604a4544559891512498a56018182054609) R26 8 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 4 71 0x198160828a928900590916098400492658a0)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 4 71 0x2224aa18910a605990961696082690658496)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 4 70 0x6aa808554126208282a1668681089165419) R27 8 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 4 70 0xa0498215a126418a552a299a16960a08021) R27 8 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 4 71 0x20a44960101820a54a195612a165188a1109)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 4 71 0x28028518454a51944a084a94452105a95688)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 4 70 0x524a180468966558a698aa8520288292698) R28 8 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 4 70 0x80222209a12a68860500292642a29622595) R28 8 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 4 71 0x2aa411961a4a98224a55289246669546410a)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 4 71 0x20624061aa66518691622204a244066a4104)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 4 70 0x42294961105490461a1945a406229154666) R29 8 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 4 70 0x4004861420840644215a28419481056448a) R29 8 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 4 70 0x4a01165a516512612950414980a48a25648)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 4 71 0x21a2961a49a264946a40a886859219822248)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 4 70 0x6126908251495058a1a080161a5225698a6) R30 8 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 4 70 0x51241a5054aa82110a52459081a10069814) R30 8 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 4 70 0x54524808154219955902a54a564a94954a6)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 4 71 0x16a18a02a18221a8a400a9a5a1a15aa14400)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 4 68 0x4580569868a52a69640850194420a2a260) R31 8 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 4 69 0x15048561444246196122a2095899249191a) R31 8 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 4 71 0x2445958498984a6290290181485448284a55)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 4 71 0x2a12019889855a5558849199265800940614)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 4 68 0x6254a0a228199860024649a15158992896) R32 8 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 4 69 0x24599202a466a52a6840a44914259865625) R32 8 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 4 70 0xa5996058886a6a4451a8492960218854555)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 4 71 0x1181a5164812a464149a8441961281561894)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 4 70 0x550496a94425a186011896885880a61a122) R33 8 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 4 70 0x9864084450866980a65041a854045886869) R33 8 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 4 69 0x1211964525924589945141442808061a9a5)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 4 71 0x1644669191065556014911002a086a446566)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 4 68 0x6aa654426a64a0259246a46aa48a48a645) R34 8 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 4 69 0x258a19914402612aa95a9451802456445aa) R34 8 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (encodedSized 4 4 71 0x1288164a46622299a29045409a65a81866a0)
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 4 71 0x1a02192620a84200064812161151819008a1)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 4 66 0x4459189422a6541861568a954248a5624) R35 8 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 4 68 0x6521151551a644219859994a6804966662) R35 8 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
def R37 : Digits := (encodedSized 4 4 71 0x12496056a6a02224490552a0115a9244882a)
theorem u37 : PowerClaim 3 F R36 1 R36 := powOneStep 3 _ _
def r37_2 : Digits := (encodedSized 4 4 71 0x105094684800a1820a05824a880859151a65)
theorem p37_2 : PowerClaim 3 F R36 2 r37_2 := by
  exact mulStep 3 F R36 R36 r37_2 (encodedSized 4 4 70 0x45909a64065058266511a4029a1611a6491) R36 8 1 1 2 (by decide) u37 u37 (by decide)
theorem p37_3 : PowerClaim 3 F R36 3 R37 := by
  exact mulStep 3 F r37_2 R36 R37 (encodedSized 4 4 70 0x48a686a651a980a019a0a5996925402aa92) R36 8 2 1 3 (by decide) p37_2 u37 (by decide)
theorem frob37 : FrobClaim 3 F 37 R37 :=
  powerStepAt 3 F R36 R37 36 37 (by decide) frob36 p37_3
def R38 : Digits := (encodedSized 4 4 71 0x22280a869415561449685851989546a18698)
theorem u38 : PowerClaim 3 F R37 1 R37 := powOneStep 3 _ _
def r38_2 : Digits := (encodedSized 4 4 71 0x21a6081516082962569a5929045551404241)
theorem p38_2 : PowerClaim 3 F R37 2 r38_2 := by
  exact mulStep 3 F R37 R37 r38_2 (encodedSized 4 4 70 0x4688a44aa580960801961061a82694962a4) R37 8 1 1 2 (by decide) u38 u38 (by decide)
theorem p38_3 : PowerClaim 3 F R37 3 R38 := by
  exact mulStep 3 F r38_2 R37 R38 (encodedSized 4 4 70 0x8908a2a58002186961a562002841244aa69) R37 8 2 1 3 (by decide) p38_2 u38 (by decide)
theorem frob38 : FrobClaim 3 F 38 R38 :=
  powerStepAt 3 F R37 R38 37 38 (by decide) frob37 p38_3
def R39 : Digits := (encodedSized 4 4 70 0x88a250186a5641210184052080895a2911a)
theorem u39 : PowerClaim 3 F R38 1 R38 := powOneStep 3 _ _
def r39_2 : Digits := (encodedSized 4 4 70 0x56055a6960a1a9a908952818a6a129aa442)
theorem p39_2 : PowerClaim 3 F R38 2 r39_2 := by
  exact mulStep 3 F R38 R38 r39_2 (encodedSized 4 4 70 0x48486015496a224a456551aa08222696866) R38 8 1 1 2 (by decide) u39 u39 (by decide)
theorem p39_3 : PowerClaim 3 F R38 3 R39 := by
  exact mulStep 3 F r39_2 R38 R39 (encodedSized 4 4 69 0x290210a280651a19a1854aa2109a065421a) R38 8 2 1 3 (by decide) p39_2 u39 (by decide)
theorem frob39 : FrobClaim 3 F 39 R39 :=
  powerStepAt 3 F R38 R39 38 39 (by decide) frob38 p39_3
def R40 : Digits := (encodedSized 4 4 71 0x21588582924510220aa8916a98a815896115)
theorem u40 : PowerClaim 3 F R39 1 R39 := powOneStep 3 _ _
def r40_2 : Digits := (encodedSized 4 4 71 0x11549898651614819a6684929456100a12aa)
theorem p40_2 : PowerClaim 3 F R39 2 r40_2 := by
  exact mulStep 3 F R39 R39 r40_2 (encodedSized 4 4 68 0x484a8946aa2166840a66a2aa5266205649) R39 8 1 1 2 (by decide) u40 u40 (by decide)
theorem p40_3 : PowerClaim 3 F R39 3 R40 := by
  exact mulStep 3 F r40_2 R39 R40 (encodedSized 4 4 69 0x21a94185224a91261508814a5484a014298) R39 8 2 1 3 (by decide) p40_2 u40 (by decide)
theorem frob40 : FrobClaim 3 F 40 R40 :=
  powerStepAt 3 F R39 R40 39 40 (by decide) frob39 p40_3
def R41 : Digits := (encodedSized 4 4 71 0x2912a25882442601a6946622665a2026a255)
theorem u41 : PowerClaim 3 F R40 1 R40 := powOneStep 3 _ _
def r41_2 : Digits := (encodedSized 4 4 69 0x29151a6a89598256224140992491212a298)
theorem p41_2 : PowerClaim 3 F R40 2 r41_2 := by
  exact mulStep 3 F R40 R40 r41_2 (encodedSized 4 4 70 0x452852555196a49840899069186492a2296) R40 8 1 1 2 (by decide) u41 u41 (by decide)
theorem p41_3 : PowerClaim 3 F R40 3 R41 := by
  exact mulStep 3 F r41_2 R40 R41 (encodedSized 4 4 68 0x55a904951299a24a1aa280822245820965) R40 8 2 1 3 (by decide) p41_2 u41 (by decide)
theorem frob41 : FrobClaim 3 F 41 R41 :=
  powerStepAt 3 F R40 R41 40 41 (by decide) frob40 p41_3
def R42 : Digits := (encodedSized 4 4 71 0x21621884a1641194aa8025114581294560a0)
theorem u42 : PowerClaim 3 F R41 1 R41 := powOneStep 3 _ _
def r42_2 : Digits := (encodedSized 4 4 69 0x1210684994651506866449a8a84aa248249)
theorem p42_2 : PowerClaim 3 F R41 2 r42_2 := by
  exact mulStep 3 F R41 R41 r42_2 (encodedSized 4 4 70 0x69126a5059645a510550a69a00a14588900) R41 8 1 1 2 (by decide) u42 u42 (by decide)
theorem p42_3 : PowerClaim 3 F R41 3 R42 := by
  exact mulStep 3 F r42_2 R41 R42 (encodedSized 4 4 68 0xa9492a18561158446520aa9858255025a6) R41 8 2 1 3 (by decide) p42_2 u42 (by decide)
theorem frob42 : FrobClaim 3 F 42 R42 :=
  powerStepAt 3 F R41 R42 41 42 (by decide) frob41 p42_3
def R43 : Digits := (encodedSized 4 4 71 0x269094288a558a581a8a46080001a908a496)
theorem u43 : PowerClaim 3 F R42 1 R42 := powOneStep 3 _ _
def r43_2 : Digits := (encodedSized 4 4 69 0x1248a00606a65a86a0860458a92654a0582)
theorem p43_2 : PowerClaim 3 F R42 2 r43_2 := by
  exact mulStep 3 F R42 R42 r43_2 (encodedSized 4 4 70 0x454206961958144004a12890264a2119186) R42 8 1 1 2 (by decide) u43 u43 (by decide)
theorem p43_3 : PowerClaim 3 F R42 3 R43 := by
  exact mulStep 3 F r43_2 R42 R43 (encodedSized 4 4 68 0x880a49429a449518525aa9469a2059566a) R42 8 2 1 3 (by decide) p43_2 u43 (by decide)
theorem frob43 : FrobClaim 3 F 43 R43 :=
  powerStepAt 3 F R42 R43 42 43 (by decide) frob42 p43_3
def R44 : Digits := (encodedSized 4 4 71 0x11415aa640268102216415289a4466588626)
theorem u44 : PowerClaim 3 F R43 1 R43 := powOneStep 3 _ _
def r44_2 : Digits := (encodedSized 4 4 71 0x124606412058541806a10969a44a44421221)
theorem p44_2 : PowerClaim 3 F R43 2 r44_2 := by
  exact mulStep 3 F R43 R43 r44_2 (encodedSized 4 4 70 0x50442065a0420606aa65499999065102598) R43 8 1 1 2 (by decide) u44 u44 (by decide)
theorem p44_3 : PowerClaim 3 F R43 3 R44 := by
  exact mulStep 3 F r44_2 R43 R44 (encodedSized 4 4 70 0x90a0a8892a401669642505a588861568480) R43 8 2 1 3 (by decide) p44_2 u44 (by decide)
theorem frob44 : FrobClaim 3 F 44 R44 :=
  powerStepAt 3 F R43 R44 43 44 (by decide) frob43 p44_3
def R45 : Digits := (encodedSized 4 4 71 0x115140980266549294245482a8864146020a)
theorem u45 : PowerClaim 3 F R44 1 R44 := powOneStep 3 _ _
def r45_2 : Digits := (encodedSized 4 4 71 0x102206109406904969919a60955802a94056)
theorem p45_2 : PowerClaim 3 F R44 2 r45_2 := by
  exact mulStep 3 F R44 R44 r45_2 (encodedSized 4 4 70 0x4a824a0a912890054052aa6042844900099) R44 8 1 1 2 (by decide) u45 u45 (by decide)
theorem p45_3 : PowerClaim 3 F R44 3 R45 := by
  exact mulStep 3 F r45_2 R44 R45 (encodedSized 4 4 70 0x4515a5422984a0825015a0868194a219491) R44 8 2 1 3 (by decide) p45_2 u45 (by decide)
theorem frob45 : FrobClaim 3 F 45 R45 :=
  powerStepAt 3 F R44 R45 44 45 (by decide) frob44 p45_3
def R46 : Digits := (encodedSized 4 4 71 0x188a0024250a51a8685522900092a82a0922)
theorem u46 : PowerClaim 3 F R45 1 R45 := powOneStep 3 _ _
def r46_2 : Digits := (encodedSized 4 4 70 0x592825691a68965a259402426522a625a28)
theorem p46_2 : PowerClaim 3 F R45 2 r46_2 := by
  exact mulStep 3 F R45 R45 r46_2 (encodedSized 4 4 70 0x4a4998500a2265505585a11496a92502496) R45 8 1 1 2 (by decide) u46 u46 (by decide)
theorem p46_3 : PowerClaim 3 F R45 3 R46 := by
  exact mulStep 3 F r46_2 R45 R46 (encodedSized 4 4 69 0x142aa0911a08105244a29986a9620a9a192) R45 8 2 1 3 (by decide) p46_2 u46 (by decide)
theorem frob46 : FrobClaim 3 F 46 R46 :=
  powerStepAt 3 F R45 R46 45 46 (by decide) frob45 p46_3
def R47 : Digits := (encodedSized 4 4 71 0x219120249a6a6a8449500116561459965aaa)
theorem u47 : PowerClaim 3 F R46 1 R46 := powOneStep 3 _ _
def r47_2 : Digits := (encodedSized 4 4 70 0xaa586068a2a18128a5102a2022114025209)
theorem p47_2 : PowerClaim 3 F R46 2 r47_2 := by
  exact mulStep 3 F R46 R46 r47_2 (encodedSized 4 4 70 0x550510615215065010126a8a484568084a8) R46 8 1 1 2 (by decide) u47 u47 (by decide)
theorem p47_3 : PowerClaim 3 F R46 3 R47 := by
  exact mulStep 3 F r47_2 R46 R47 (encodedSized 4 4 69 0x20646590469a051290966a1262081685664) R46 8 2 1 3 (by decide) p47_2 u47 (by decide)
theorem frob47 : FrobClaim 3 F 47 R47 :=
  powerStepAt 3 F R46 R47 46 47 (by decide) frob46 p47_3
def R48 : Digits := (encodedSized 4 4 71 0x1529126aaa05612565a6a55a0215269926a6)
theorem u48 : PowerClaim 3 F R47 1 R47 := powOneStep 3 _ _
def r48_2 : Digits := (encodedSized 4 4 71 0x146286052a0a4468925a10698899561aa055)
theorem p48_2 : PowerClaim 3 F R47 2 r48_2 := by
  exact mulStep 3 F R47 R47 r48_2 (encodedSized 4 4 70 0x4620802a212128644058a1a5598245609a8) R47 8 1 1 2 (by decide) u48 u48 (by decide)
theorem p48_3 : PowerClaim 3 F R47 3 R48 := by
  exact mulStep 3 F r48_2 R47 R48 (encodedSized 4 4 70 0xa6095558690a65064a6125952549a599860) R47 8 2 1 3 (by decide) p48_2 u48 (by decide)
theorem frob48 : FrobClaim 3 F 48 R48 :=
  powerStepAt 3 F R47 R48 47 48 (by decide) frob47 p48_3
def R49 : Digits := (encodedSized 4 4 71 0x2015944589118a5912858451285999815459)
theorem u49 : PowerClaim 3 F R48 1 R48 := powOneStep 3 _ _
def r49_2 : Digits := (encodedSized 4 4 71 0x159595202265894209426a211a10084a5412)
theorem p49_2 : PowerClaim 3 F R48 2 r49_2 := by
  exact mulStep 3 F R48 R48 r49_2 (encodedSized 4 4 70 0x6224952010a8a1a4441001512655a0482a5) R48 8 1 1 2 (by decide) u49 u49 (by decide)
theorem p49_3 : PowerClaim 3 F R48 3 R49 := by
  exact mulStep 3 F r49_2 R48 R49 (encodedSized 4 4 70 0x6169249065118186828896a505a20aa8550) R48 8 2 1 3 (by decide) p49_2 u49 (by decide)
theorem frob49 : FrobClaim 3 F 49 R49 :=
  powerStepAt 3 F R48 R49 48 49 (by decide) frob48 p49_3
def R50 : Digits := (encodedSized 4 4 68 0x4420a84465298a5a4451816aa94405a11a)
theorem u50 : PowerClaim 3 F R49 1 R49 := powOneStep 3 _ _
def r50_2 : Digits := (encodedSized 4 4 71 0x2129165a41664219020a9911001861544529)
theorem p50_2 : PowerClaim 3 F R49 2 r50_2 := by
  exact mulStep 3 F R49 R49 r50_2 (encodedSized 4 4 70 0x40a9414201a288119542520442088981654) R49 8 1 1 2 (by decide) u50 u50 (by decide)
theorem p50_3 : PowerClaim 3 F R49 3 R50 := by
  exact mulStep 3 F r50_2 R49 R50 (encodedSized 4 4 70 0x48584845a602199502951290200028280a1) R49 8 2 1 3 (by decide) p50_2 u50 (by decide)
theorem frob50 : FrobClaim 3 F 50 R50 :=
  powerStepAt 3 F R49 R50 49 50 (by decide) frob49 p50_3
def R51 : Digits := (encodedSized 4 4 71 0x28504152200144a556445414492549649609)
theorem u51 : PowerClaim 3 F R50 1 R50 := powOneStep 3 _ _
def r51_2 : Digits := (encodedSized 4 4 71 0x2100800569a0964185960922504a04550895)
theorem p51_2 : PowerClaim 3 F R50 2 r51_2 := by
  exact mulStep 3 F R50 R50 r51_2 (encodedSized 4 3 64 0x48a2a52a91a14524aa9150149825a088) R50 8 1 1 2 (by decide) u51 u51 (by decide)
theorem p51_3 : PowerClaim 3 F R50 3 R51 := by
  exact mulStep 3 F r51_2 R50 R51 (encodedSized 4 4 67 0x20029605114400194a24628a2a6685884a) R50 8 2 1 3 (by decide) p51_2 u51 (by decide)
theorem frob51 : FrobClaim 3 F 51 R51 :=
  powerStepAt 3 F R50 R51 50 51 (by decide) frob50 p51_3
def R52 : Digits := (encodedSized 4 4 71 0x2a040241204220941299518a99841820a024)
theorem u52 : PowerClaim 3 F R51 1 R51 := powOneStep 3 _ _
def r52_2 : Digits := (encodedSized 4 4 71 0x26956548a04a94904556500584116060a482)
theorem p52_2 : PowerClaim 3 F R51 2 r52_2 := by
  exact mulStep 3 F R51 R51 r52_2 (encodedSized 4 4 70 0x65188090165829025024a2644616000a005) R51 8 1 1 2 (by decide) u52 u52 (by decide)
theorem p52_3 : PowerClaim 3 F R51 3 R52 := by
  exact mulStep 3 F r52_2 R51 R52 (encodedSized 4 4 70 0x416090956914141028604825905988854a9) R51 8 2 1 3 (by decide) p52_2 u52 (by decide)
theorem frob52 : FrobClaim 3 F 52 R52 :=
  powerStepAt 3 F R51 R52 51 52 (by decide) frob51 p52_3
def R53 : Digits := (encodedSized 4 4 71 0x196559114a6a44804a552a65951206585950)
theorem u53 : PowerClaim 3 F R52 1 R52 := powOneStep 3 _ _
def r53_2 : Digits := (encodedSized 4 4 71 0x220990a0102604986a59192591a620406554)
theorem p53_2 : PowerClaim 3 F R52 2 r53_2 := by
  exact mulStep 3 F R52 R52 r53_2 (encodedSized 4 4 70 0x62959189921a104065542661840a8160424) R52 8 1 1 2 (by decide) u53 u53 (by decide)
theorem p53_3 : PowerClaim 3 F R52 3 R53 := by
  exact mulStep 3 F r53_2 R52 R53 (encodedSized 4 4 70 0x59a4285a58a004969818001818a08012440) R52 8 2 1 3 (by decide) p53_2 u53 (by decide)
theorem frob53 : FrobClaim 3 F 53 R53 :=
  powerStepAt 3 F R52 R53 52 53 (by decide) frob52 p53_3
def R54 : Digits := (encodedSized 4 4 71 0x1284a8946282204014652154aa91212526a2)
theorem u54 : PowerClaim 3 F R53 1 R53 := powOneStep 3 _ _
def r54_2 : Digits := (encodedSized 4 4 70 0x542a6509280295192806a42201524922891)
theorem p54_2 : PowerClaim 3 F R53 2 r54_2 := by
  exact mulStep 3 F R53 R53 r54_2 (encodedSized 4 4 70 0x506484898a4004611424156259821459059) R53 8 1 1 2 (by decide) u54 u54 (by decide)
theorem p54_3 : PowerClaim 3 F R53 3 R54 := by
  exact mulStep 3 F r54_2 R53 R54 (encodedSized 4 4 69 0x116412024646085a10810aa5a8806644216) R53 8 2 1 3 (by decide) p54_2 u54 (by decide)
theorem frob54 : FrobClaim 3 F 54 R54 :=
  powerStepAt 3 F R53 R54 53 54 (by decide) frob53 p54_3
def R55 : Digits := (encodedSized 4 4 70 0x95210628254a59169014996a596aaaa8069)
theorem u55 : PowerClaim 3 F R54 1 R54 := powOneStep 3 _ _
def r55_2 : Digits := (encodedSized 4 4 71 0x19485019112a664906191241542218aa1994)
theorem p55_2 : PowerClaim 3 F R54 2 r55_2 := by
  exact mulStep 3 F R54 R54 r55_2 (encodedSized 4 4 70 0x45a00928a91288a221850a2565a1054895a) R54 8 1 1 2 (by decide) u55 u55 (by decide)
theorem p55_3 : PowerClaim 3 F R54 3 R55 := by
  exact mulStep 3 F r55_2 R54 R55 (encodedSized 4 4 70 0x6155098a98060608a42a262992521aa8a49) R54 8 2 1 3 (by decide) p55_2 u55 (by decide)
theorem frob55 : FrobClaim 3 F 55 R55 :=
  powerStepAt 3 F R54 R55 54 55 (by decide) frob54 p55_3
def R56 : Digits := (encodedSized 4 4 71 0x1044682a9a16549819292806084828a069a6)
theorem u56 : PowerClaim 3 F R55 1 R55 := powOneStep 3 _ _
def r56_2 : Digits := (encodedSized 4 4 71 0x202561154a44902a1021408141856169485a)
theorem p56_2 : PowerClaim 3 F R55 2 r56_2 := by
  exact mulStep 3 F R55 R55 r56_2 (encodedSized 4 4 68 0x5841869529194189459219541aa0492951) R55 8 1 1 2 (by decide) u56 u56 (by decide)
theorem p56_3 : PowerClaim 3 F R55 3 R56 := by
  exact mulStep 3 F r56_2 R55 R56 (encodedSized 4 4 69 0x1aa9699498a119429a0441a221158466a14) R55 8 2 1 3 (by decide) p56_2 u56 (by decide)
theorem frob56 : FrobClaim 3 F 56 R56 :=
  powerStepAt 3 F R55 R56 55 56 (by decide) frob55 p56_3
def R57 : Digits := (encodedSized 4 4 71 0x1148896a96406058a080082986a0255604a5)
theorem u57 : PowerClaim 3 F R56 1 R56 := powOneStep 3 _ _
def r57_2 : Digits := (encodedSized 4 4 71 0x201a250a5a562225a69a4648045a420aa540)
theorem p57_2 : PowerClaim 3 F R56 2 r57_2 := by
  exact mulStep 3 F R56 R56 r57_2 (encodedSized 4 4 70 0x42480690844a4952900419910a120859452) R56 8 1 1 2 (by decide) u57 u57 (by decide)
theorem p57_3 : PowerClaim 3 F R56 3 R57 := by
  exact mulStep 3 F r57_2 R56 R57 (encodedSized 4 4 70 0x820468a16590118a069966201a915492451) R56 8 2 1 3 (by decide) p57_2 u57 (by decide)
theorem frob57 : FrobClaim 3 F 57 R57 :=
  powerStepAt 3 F R56 R57 56 57 (by decide) frob56 p57_3
def R58 : Digits := (encodedSized 4 4 71 0x10599154245505aa88a44556464104954116)
theorem u58 : PowerClaim 3 F R57 1 R57 := powOneStep 3 _ _
def r58_2 : Digits := (encodedSized 4 4 70 0x952659a8465a485892159195008a9911141)
theorem p58_2 : PowerClaim 3 F R57 2 r58_2 := by
  exact mulStep 3 F R57 R57 r58_2 (encodedSized 4 4 70 0x4a9650a410685244a1950045200858a9044) R57 8 1 1 2 (by decide) u58 u58 (by decide)
theorem p58_3 : PowerClaim 3 F R57 3 R58 := by
  exact mulStep 3 F r58_2 R57 R58 (encodedSized 4 4 69 0x2459425296285a815122214a826a4011a69) R57 8 2 1 3 (by decide) p58_2 u58 (by decide)
theorem frob58 : FrobClaim 3 F 58 R58 :=
  powerStepAt 3 F R57 R58 57 58 (by decide) frob57 p58_3
def R59 : Digits := (encodedSized 4 4 71 0x1294842286409295429581a910911514059a)
theorem u59 : PowerClaim 3 F R58 1 R58 := powOneStep 3 _ _
def r59_2 : Digits := (encodedSized 4 4 71 0x116a840a282018a026144912226665199859)
theorem p59_2 : PowerClaim 3 F R58 2 r59_2 := by
  exact mulStep 3 F R58 R58 r59_2 (encodedSized 4 4 70 0x422505245a5691a80498894082505a49a14) R58 8 1 1 2 (by decide) u59 u59 (by decide)
theorem p59_3 : PowerClaim 3 F R58 3 R59 := by
  exact mulStep 3 F r59_2 R58 R59 (encodedSized 4 4 70 0x464618a0492a26862588a284859961a1960) R58 8 2 1 3 (by decide) p59_2 u59 (by decide)
theorem frob59 : FrobClaim 3 F 59 R59 :=
  powerStepAt 3 F R58 R59 58 59 (by decide) frob58 p59_3
def R60 : Digits := (encodedSized 4 4 71 0x24a911a98096681611180411014644064848)
theorem u60 : PowerClaim 3 F R59 1 R59 := powOneStep 3 _ _
def r60_2 : Digits := (encodedSized 4 4 71 0x1aa80401888294610168226522569a549942)
theorem p60_2 : PowerClaim 3 F R59 2 r60_2 := by
  exact mulStep 3 F R59 R59 r60_2 (encodedSized 4 4 70 0x4565a194841a809a6692a0a94500246a601) R59 8 1 1 2 (by decide) u60 u60 (by decide)
theorem p60_3 : PowerClaim 3 F R59 3 R60 := by
  exact mulStep 3 F r60_2 R59 R60 (encodedSized 4 4 70 0x6614605694498808916029015a40a01520a) R59 8 2 1 3 (by decide) p60_2 u60 (by decide)
theorem frob60 : FrobClaim 3 F 60 R60 :=
  powerStepAt 3 F R59 R60 59 60 (by decide) frob59 p60_3
def R61 : Digits := (encodedSized 4 4 71 0x216a540608891600914a110195a451649284)
theorem u61 : PowerClaim 3 F R60 1 R60 := powOneStep 3 _ _
def r61_2 : Digits := (encodedSized 4 4 69 0x21801298446868459146645480a28256065)
theorem p61_2 : PowerClaim 3 F R60 2 r61_2 := by
  exact mulStep 3 F R60 R60 r61_2 (encodedSized 4 4 70 0x56616162196610520894a2161a169298101) R60 8 1 1 2 (by decide) u61 u61 (by decide)
theorem p61_3 : PowerClaim 3 F R60 3 R61 := by
  exact mulStep 3 F r61_2 R60 R61 (encodedSized 4 4 68 0x684454a0592815998180a96a9a218842a8) R60 8 2 1 3 (by decide) p61_2 u61 (by decide)
theorem frob61 : FrobClaim 3 F 61 R61 :=
  powerStepAt 3 F R60 R61 60 61 (by decide) frob60 p61_3
def R62 : Digits := (encodedSized 4 4 68 0x82a822185640a111a865a4260496994220)
theorem u62 : PowerClaim 3 F R61 1 R61 := powOneStep 3 _ _
def r62_2 : Digits := (encodedSized 4 4 71 0x118a40962092491248944648242814a08aa5)
theorem p62_2 : PowerClaim 3 F R61 2 r62_2 := by
  exact mulStep 3 F R61 R61 r62_2 (encodedSized 4 4 70 0x4561628a8646a6a2a14186414950a42aa41) R61 8 1 1 2 (by decide) u62 u62 (by decide)
theorem p62_3 : PowerClaim 3 F R61 3 R62 := by
  exact mulStep 3 F r62_2 R61 R62 (encodedSized 4 4 70 0x82a229220a89561446a264966669a995868) R61 8 2 1 3 (by decide) p62_2 u62 (by decide)
theorem frob62 : FrobClaim 3 F 62 R62 :=
  powerStepAt 3 F R61 R62 61 62 (by decide) frob61 p62_3
def R63 : Digits := (encodedSized 4 4 71 0x201a4a52a29aa15801555895411029104954)
theorem u63 : PowerClaim 3 F R62 1 R62 := powOneStep 3 _ _
def r63_2 : Digits := (encodedSized 4 4 71 0x1811544560a6810920409501405905554a99)
theorem p63_2 : PowerClaim 3 F R62 2 r63_2 := by
  exact mulStep 3 F R62 R62 r63_2 (encodedSized 4 3 64 0x42049a962a2852648982a4421018a265) R62 8 1 1 2 (by decide) u63 u63 (by decide)
theorem p63_3 : PowerClaim 3 F R62 3 R63 := by
  exact mulStep 3 F r63_2 R62 R63 (encodedSized 4 4 67 0x249201a55a600101a62641524525616054) R62 8 2 1 3 (by decide) p63_2 u63 (by decide)
theorem frob63 : FrobClaim 3 F 63 R63 :=
  powerStepAt 3 F R62 R63 62 63 (by decide) frob62 p63_3
def R64 : Digits := (encodedSized 4 4 70 0x99452416106965999a05555a084a6559a06)
theorem u64 : PowerClaim 3 F R63 1 R63 := powOneStep 3 _ _
def r64_2 : Digits := (encodedSized 4 4 71 0x1046a615241002a848126490819268824a11)
theorem p64_2 : PowerClaim 3 F R63 2 r64_2 := by
  exact mulStep 3 F R63 R63 r64_2 (encodedSized 4 4 70 0x40801040216048556194aa4a52605aa4549) R63 8 1 1 2 (by decide) u64 u64 (by decide)
theorem p64_3 : PowerClaim 3 F R63 3 R64 := by
  exact mulStep 3 F r64_2 R63 R64 (encodedSized 4 4 70 0x82089aaa6a0a00262866a94806a565546a6) R63 8 2 1 3 (by decide) p64_2 u64 (by decide)
theorem frob64 : FrobClaim 3 F 64 R64 :=
  powerStepAt 3 F R63 R64 63 64 (by decide) frob63 p64_3
def R65 : Digits := (encodedSized 4 4 71 0x242a8a814a5629a5a554915a26a8422162a5)
theorem u65 : PowerClaim 3 F R64 1 R64 := powOneStep 3 _ _
def r65_2 : Digits := (encodedSized 4 4 70 0xaa5280a00980a00a06968a55a60528555aa)
theorem p65_2 : PowerClaim 3 F R64 2 r65_2 := by
  exact mulStep 3 F R64 R64 r65_2 (encodedSized 4 4 68 0x52a95062a42415a6056568aa2129886441) R64 8 1 1 2 (by decide) u65 u65 (by decide)
theorem p65_3 : PowerClaim 3 F R64 3 R65 := by
  exact mulStep 3 F r65_2 R64 R65 (encodedSized 4 4 68 0x4449a14898592918250a06a8991a856514) R64 8 2 1 3 (by decide) p65_2 u65 (by decide)
theorem frob65 : FrobClaim 3 F 65 R65 :=
  powerStepAt 3 F R64 R65 64 65 (by decide) frob64 p65_3
def R66 : Digits := (encodedSized 4 4 69 0x16680550984960a48298029581604025a94)
theorem u66 : PowerClaim 3 F R65 1 R65 := powOneStep 3 _ _
def r66_2 : Digits := (encodedSized 4 4 70 0x4841904946001161498904a6281948611a1)
theorem p66_2 : PowerClaim 3 F R65 2 r66_2 := by
  exact mulStep 3 F R65 R65 r66_2 (encodedSized 4 4 70 0x5421942181a2585510a959a1a4051122924) R65 8 1 1 2 (by decide) u66 u66 (by decide)
theorem p66_3 : PowerClaim 3 F R65 3 R66 := by
  exact mulStep 3 F r66_2 R65 R66 (encodedSized 4 4 69 0x25815888251185920649852229422222486) R65 8 2 1 3 (by decide) p66_2 u66 (by decide)
theorem frob66 : FrobClaim 3 F 66 R66 :=
  powerStepAt 3 F R65 R66 65 66 (by decide) frob65 p66_3
def R67 : Digits := (encodedSized 4 4 71 0x16295110612a2aaa2a489a20824511a15189)
theorem u67 : PowerClaim 3 F R66 1 R66 := powOneStep 3 _ _
def r67_2 : Digits := (encodedSized 4 4 71 0x2a96496198251242a895220280088220208a)
theorem p67_2 : PowerClaim 3 F R66 2 r67_2 := by
  exact mulStep 3 F R66 R66 r67_2 (encodedSized 4 4 66 0x688049044561210a52a81188815248542) R66 8 1 1 2 (by decide) u67 u67 (by decide)
theorem p67_3 : PowerClaim 3 F R66 3 R67 := by
  exact mulStep 3 F r67_2 R66 R67 (encodedSized 4 4 68 0x9919926112608150489054615048200529) R66 8 2 1 3 (by decide) p67_2 u67 (by decide)
theorem frob67 : FrobClaim 3 F 67 R67 :=
  powerStepAt 3 F R66 R67 66 67 (by decide) frob66 p67_3
def R68 : Digits := (encodedSized 4 4 71 0x284940a22a16914465411845262452a50225)
theorem u68 : PowerClaim 3 F R67 1 R67 := powOneStep 3 _ _
def r68_2 : Digits := (encodedSized 4 4 71 0x261244a0080981896059a05a6151a9a58641)
theorem p68_2 : PowerClaim 3 F R67 2 r68_2 := by
  exact mulStep 3 F R67 R67 r68_2 (encodedSized 4 4 70 0x6925684129162a19a248449440868191948) R67 8 1 1 2 (by decide) u68 u68 (by decide)
theorem p68_3 : PowerClaim 3 F R67 3 R68 := by
  exact mulStep 3 F r68_2 R67 R68 (encodedSized 4 4 70 0x8581694059884481859a8a5682591519448) R67 8 2 1 3 (by decide) p68_2 u68 (by decide)
theorem frob68 : FrobClaim 3 F 68 R68 :=
  powerStepAt 3 F R67 R68 67 68 (by decide) frob67 p68_3
def R69 : Digits := (encodedSized 4 4 71 0x1649a182a228a14095a59115906605a92aa0)
theorem u69 : PowerClaim 3 F R68 1 R68 := powOneStep 3 _ _
def r69_2 : Digits := (encodedSized 4 4 71 0x152256191020a828540894956250658606a9)
theorem p69_2 : PowerClaim 3 F R68 2 r69_2 := by
  exact mulStep 3 F R68 R68 r69_2 (encodedSized 4 4 70 0x65aa600492596a616585aa1004a46919240) R68 8 1 1 2 (by decide) u69 u69 (by decide)
theorem p69_3 : PowerClaim 3 F R68 3 R69 := by
  exact mulStep 3 F r69_2 R68 R69 (encodedSized 4 4 70 0x9458520588140a150a68401485566210166) R68 8 2 1 3 (by decide) p69_2 u69 (by decide)
theorem frob69 : FrobClaim 3 F 69 R69 :=
  powerStepAt 3 F R68 R69 68 69 (by decide) frob68 p69_3
def R70 : Digits := (encodedSized 4 4 71 0x25649a600961064a9565105a459812405005)
theorem u70 : PowerClaim 3 F R69 1 R69 := powOneStep 3 _ _
def r70_2 : Digits := (encodedSized 4 4 71 0x260499164181061495551a01201912a54445)
theorem p70_2 : PowerClaim 3 F R69 2 r70_2 := by
  exact mulStep 3 F R69 R69 r70_2 (encodedSized 4 4 70 0x6862a4962a08819082092a4859848646961) R69 8 1 1 2 (by decide) u70 u70 (by decide)
theorem p70_3 : PowerClaim 3 F R69 3 R70 := by
  exact mulStep 3 F r70_2 R69 R70 (encodedSized 4 4 70 0x8448a00229652428865262a8209a4522041) R69 8 2 1 3 (by decide) p70_2 u70 (by decide)
theorem frob70 : FrobClaim 3 F 70 R70 :=
  powerStepAt 3 F R69 R70 69 70 (by decide) frob69 p70_3
def R71 : Digits := (Digits.leaf [0, 1])
theorem u71 : PowerClaim 3 F R70 1 R70 := powOneStep 3 _ _
def r71_2 : Digits := (encodedSized 4 4 71 0x129a146999291188492a0491049a460a2686)
theorem p71_2 : PowerClaim 3 F R70 2 r71_2 := by
  exact mulStep 3 F R70 R70 r71_2 (encodedSized 4 4 70 0x58090a184516681a806915000a098692405) R70 8 1 1 2 (by decide) u71 u71 (by decide)
theorem p71_3 : PowerClaim 3 F R70 3 R71 := by
  exact mulStep 3 F r71_2 R70 R71 (encodedSized 4 4 70 0x995085485521020a665aa9668a29a45a191) R70 8 2 1 3 (by decide) p71_2 u71 (by decide)
theorem frob71 : FrobClaim 3 F 71 R71 :=
  powerStepAt 3 F R70 R71 70 71 (by decide) frob70 p71_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 4 71 0x121a9580668148a99286a9494415648a8049) (Digits.leaf [1, 0, 1]) (encoded 2 3 0x8080000009000e9) (encoded 4 4 0x441551015101226545165011004441100000) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 71 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 71 (by decide) (by decide) (by decide) R71 frob71 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 35 at hle
  change d ∣ 71 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor234
