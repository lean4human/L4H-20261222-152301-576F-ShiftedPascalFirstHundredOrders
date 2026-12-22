import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor145
def F : Digits := (encodedSized 2 1 16 0xac01)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 2 F 0 R0 := rootStep 2 _
def R1 : Digits := (Digits.leaf [0, 0, 1])
theorem frob1 : FrobClaim 2 F 1 R1 :=
  squareStep F R0 R1 (Digits.leaf []) 4 0 1 (by decide) frob0 (by decide)
def R2 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem frob2 : FrobClaim 2 F 2 R2 :=
  squareStep F R1 R2 (Digits.leaf []) 4 1 2 (by decide) frob1 (by decide)
def R3 : Digits := (encodedSized 2 1 9 0x100)
theorem frob3 : FrobClaim 2 F 3 R3 :=
  squareStep F R2 R3 (Digits.leaf []) 4 2 3 (by decide) frob2 (by decide)
def R4 : Digits := (encodedSized 2 1 15 0x5802)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf [0, 1]) 5 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 1 14 0x3781)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 14 0x2b85) 5 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 1 14 0x38d5)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 12 0x8d4) 5 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 1 15 0x6d42)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 12 0x853) 5 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 1 15 0x675f)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 1 14 0x235b) 5 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 1 14 0x36a2)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 14 0x23f7) 5 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 1 15 0x64d2)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 12 0x8d6) 5 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 1 13 0x16fb)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 1 14 0x23ff) 5 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 1 15 0x77fd)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 1 10 0x2b8) 5 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 1 14 0x243d)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 1 14 0x216c) 5 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 1 15 0x4b16)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 1 12 0xa47) 5 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (Digits.leaf [0, 1])
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 1 14 0x2916) 5 14 15 (by decide) frob14 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 1 14 0x3200) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x4000) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 1 14 0x2aa1) (encoded 2 0 0x43) (encoded 2 2 0x10801) (encoded 2 1 0x100) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 1 14 0x3783) (encodedSized 2 1 15 0x6f68) (encoded 2 1 0x11b9) (Digits.leaf [1]) (encoded 4 2 0x11595555541000) frob5 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 15 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 15 (by decide) (by decide) (by decide) R15 frob15 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 7 at hle
  change d ∣ 15 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he5 : d = 5
  · subst d; exact coprime5
  interval_cases d <;> norm_num at *
end Factor145

namespace Factor146
def F : Digits := (encodedSized 2 1 16 0xb1e5)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 2 F 0 R0 := rootStep 2 _
def R1 : Digits := (Digits.leaf [0, 0, 1])
theorem frob1 : FrobClaim 2 F 1 R1 :=
  squareStep F R0 R1 (Digits.leaf []) 4 0 1 (by decide) frob0 (by decide)
def R2 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem frob2 : FrobClaim 2 F 2 R2 :=
  squareStep F R1 R2 (Digits.leaf []) 4 1 2 (by decide) frob1 (by decide)
def R3 : Digits := (encodedSized 2 1 9 0x100)
theorem frob3 : FrobClaim 2 F 3 R3 :=
  squareStep F R2 R3 (Digits.leaf []) 4 2 3 (by decide) frob2 (by decide)
def R4 : Digits := (encodedSized 2 1 15 0x63ca)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf [0, 1]) 5 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 1 14 0x2cae)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 14 0x25a2) 5 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 1 15 0x7672)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 12 0xb1e) 5 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 1 10 0x358)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 14 0x276c) 5 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 1 14 0x2f8d)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (Digits.leaf [1, 0, 0, 1]) 5 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 1 15 0x4cba)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 12 0xb17) 5 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 1 14 0x3545)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 14 0x2eb5) 5 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (Digits.leaf [1, 1, 1, 1])
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 1 12 0x946) 5 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (Digits.leaf [1, 0, 1, 0, 1, 0, 1])
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (Digits.leaf []) 4 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 1 13 0x1111)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (Digits.leaf []) 4 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 1 15 0x7c61)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 1 10 0x2e0) 5 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (Digits.leaf [0, 1])
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 1 14 0x27df) 5 14 15 (by decide) frob14 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 1 14 0x37ae) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x4e18) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 1 15 0x4ee2) (encoded 2 0 0xa1) (encoded 2 2 0x1030a1) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 1 14 0x2cac) (Digits.leaf [1, 0, 1, 0, 0, 1, 1]) (Digits.leaf [1, 0, 0, 1, 1]) (encoded 2 0 0x41) (encoded 2 1 0x2080) frob5 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 15 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 15 (by decide) (by decide) (by decide) R15 frob15 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 7 at hle
  change d ∣ 15 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he5 : d = 5
  · subst d; exact coprime5
  interval_cases d <;> norm_num at *
end Factor146

namespace Factor147
def F : Digits := (encodedSized 8 3 59 0x608624824916625182403184608d905b31340040449c)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 5 F 0 R0 := rootStep 5 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 5 F R0 1 R0 := powOneStep 5 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 5 F R0 2 r1_2 := by
  exact mulStep 5 F R0 R0 r1_2 (Digits.leaf []) R0 6 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 5 F R0 4 r1_4 := by
  exact mulStep 5 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 6 2 2 4 (by decide) p1_2 p1_2 (by decide)
theorem p1_5 : PowerClaim 5 F R0 5 R1 := by
  exact mulStep 5 F r1_4 R0 R1 (Digits.leaf []) R0 6 4 1 5 (by decide) p1_4 u1 (by decide)
theorem frob1 : FrobClaim 5 F 1 R1 :=
  powerStepAt 5 F R0 R1 0 1 (by decide) frob0 p1_5
def R2 : Digits := (encodedSized 2 2 26 0x2000000)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 2 2 21 0x100000)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf []) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf []) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 3 52 0x8000000000000006004a00000000008004a0621)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 2 3 51 0x4000000000000)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (Digits.leaf []) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 3 58 0x128d048c8204d02ca9246807230c92dc25b6d88d0424)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 3 43 0x4949b08c2c924809284952320325804c) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 25 0x28da61444101161b6d1) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 3 58 0x1031c08a69371c2c23234080846e4611304448092282)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 3 55 0x6004000000000009811c4180000000600dc450641)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 3 45 0x12526c230b2492012500935204526e4850) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 3 55 0xa14249114e480188b50c4432500cc4938006c4290)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 3 51 0x6024c8400518535044e485c4a225b01c4d8224) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 3 48 0x71c0dc4ca4136432e38ca9104038445046e2) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 3 58 0x232518822612c82c029a2d95092a164900871960265c)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 3 57 0x209209328c2e40882516d10844cc90a6c081391c6c3)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 3 57 0x48d964c8532e009a71851b85a2082e2202714284714) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 3 58 0xc82349b0c341c81c3080d430a70c4202114c049c818)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 3 55 0x12284c64422081c72001a4900da0889088e4624289) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 3 57 0x212352102360a66048381a2a4211908918063851664) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 3 58 0x104221200e08c43094990138498204d98d96010c9850)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 3 57 0x360a6502604e480491b0186a204381c29971c6504c1)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 3 57 0x109481891a71a42240b0996598610884426db0d3308) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 3 58 0x112614d444c7028443032430918206626c2121810621)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 3 55 0x1112842c96228e220928945a2d2242298662051060) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 3 57 0x36808436dc1144e02028e228269068210381b5046c9) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 3 58 0x90a48dc4102038448982d269380c72311a65344830a)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 3 57 0x221a4084504c825c2dc6198d14a271c05408491989a)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 3 57 0x48892900102e06448cc68a64a11b0228d8292618922) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 3 58 0x196832d92d38d29102882020086c90536994e069b4a3)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 3 55 0x11c0c46402a14ca8230514e168308c70804b0c0024) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 3 57 0x161212430b64c51406280141226211b10250a0a140a) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 3 58 0x236588a12806012cc50281c5118db8034816c33210c2)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 3 58 0x1112028231881812469b48006189b30121c11344b11b)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 3 57 0x17232922023114520038a48dc64a09b89405a7184cc) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 3 57 0x121150c69c85431a84b88b02050c9135106d985a4a2)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 3 57 0x47220002186816db6094c42212a140171c65c65a803) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 3 56 0x2e40d18e42894da22226072021c0612104d0263023) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 3 58 0x1861340a2140600980d065991b6022824810db10400c)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 3 56 0x84148084420b08c6a44408e0921482462004913062)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 3 57 0x10c32948a12e380a4982d901200c3028cb2c265b91b) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 3 58 0xc0da08a0190d82646c00606086123182d160b2d228c)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 3 53 0x18204dc65c8a24630d22126916d2890859090880) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 3 57 0x46d42941037000e485c8d98d144a3100090dc24b491) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 3 58 0x1b21a8938435144812584818db0d82ca920704314512)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 3 56 0x8428e10d989288a08c40225265344b69345b014663)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 3 57 0x488a44c0c36d94da0d46c425022081c651909302212) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 3 57 0x18cc44b08b09a28980a8a00918e10486e2662200053)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 3 53 0x18110534122214da6c3920809219221051240684) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 3 56 0x61001125a20990c6537112d928a223918494324248) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 3 58 0x2121846208445466160b0590130dc8108a4413902311)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 3 57 0x22612e02e12508614e061328a06341068b68221a210)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 3 57 0x449470a2420da20b2416c462221c51101b2540524d1) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 3 54 0x929308b2808e49180205085014823036c931a6d4)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 3 55 0x11b0844c36ca06384369b88b8a16124db8c2003324) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 3 53 0x386170b85b6d36db64311a65a2a004a308882063) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 3 58 0x1188c71b0036198204226036146d26513116514d4212)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 3 57 0x30db6418c385942250081421c1112632886c34596dc)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 3 57 0x18cc0838e428c71a8482a000b6414c892380a61205b) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 3 58 0x106086a41196a02a160069901861404280b65a714611)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 3 55 0x1228608007140604249016882ca4619240036e2058) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 3 57 0x310070280b8cc1012640614e30e029348421045a889) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 3 58 0x1126080c31b2524890184615194c2708658003218202)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 3 58 0x90448846240cb0492144c40a370b8d00946624a4119)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 3 57 0x460361468801a2ca26222070184811031451130268a) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 3 58 0x1842110a4cb45346200c0e40638180493136e004265a)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 3 57 0x17112a24c306224090211111402369252101b6c9841) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 3 57 0x182110900989844b6098e16122524e1699709084023) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 3 57 0x106270b8088542202e224a6c185c1036632da29445b)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 3 58 0x224e20898882088900086e04000412a008081a68320c)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 3 57 0x46d901b5045212224524416dc30a31c4216d24606c8) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 3 58 0x1820468905c02111266089c82128861a0118138a1800)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 3 57 0x148481a1236242cc8a221150425181c0e14c10d4924) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 3 57 0x19200e36630e400482361b24b5218da46431069b6d3) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 3 58 0x244544930e10001023028934514482e08a44148824d4)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 3 58 0x1828b84c49c10069425001b8db9038d98dc8d965141b)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 3 55 0x4b4a07245128a44e468185c92129b51a080211714) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 3 58 0x2152384440201a3236c400a4ca4624d868b448418099)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 3 57 0x480b0a32a282425860048a2136228880ca4c466480a) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 3 56 0x80911a8245092a09191100a26023104c06c00506d9) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 3 57 0x480b6e10418194900928505084534846548db4da510)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 3 58 0x1b8da2430994db4cb4a14896498a30d43194002d1493)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 3 57 0x16000d12cc4e070b70129c89364c0590500d08c8912) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 3 58 0x1a2d821a22366340b2e0841293622308692291703722)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 3 57 0x44094d24205046988c82d26d02cb66365111c00448b) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 3 57 0x240486025b45c3010512406e184c31b0cc0d16a449a) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 3 57 0x12822d26008d008a6c43014e431c32029c0da44271b)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 3 58 0x117000428a16228042914018538a48a405c4480a1654)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 3 55 0x5c6916186030005218444582cc0a22e090c6a28a4) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 3 58 0x140908d905b62161a30b12221242269300a62020128b)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 3 57 0x465385a8e27086802a38c362240470144004b69c08a) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 3 56 0x69924891c7188d88ca68b6db60250412410a2db90b) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 3 58 0x1b61170380c69c69024b60364a6d841c0a2888214421)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 3 58 0x182422a09092d985b5226d801b9232188db5014518a1)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 3 55 0x5b6c224185c25a92384885485144464965a321512) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 3 58 0x2000071421424088c4a34a128a60b8492d306020408b)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 3 57 0x48010e28248e44d869310a8610122e111b2082444e2) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 3 56 0x8c84d12194e490a28470085b01c02211050984889a) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 3 58 0x207132da0414c94e38e46e04da8d04618202cc862289)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 3 58 0x1a24c8246820931208a18208d124a25310280261310c)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 3 57 0x45088410200c18c80cc04b2899226dc7082220c3213) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 3 58 0x1b8d800881380a71b6092129222db7131222c0508422)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 3 57 0x42434900a12e24dc80a2018c990c90a2d12e3088461) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 3 57 0x44882d845a30250c60a29a8da05825b41c3114d328c) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 3 58 0x188932d95187241200d328264c0223246a12c2298843)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 3 57 0x42a40524506a100b3045044c48800936d3058923251)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 3 57 0x121b31b06111a5048dc5046882d390449a90229c640) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 3 57 0x16200d07048914c20e345270b26269110231c45208c)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 3 55 0x616118884d34d02e052410371928851a48190940b) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 3 56 0x86264240345b65212149b8d43115112d47040a3114) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 3 58 0xc0619180586185080880530814986c02e025464a904)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 3 58 0x1241209c4418000818243045187112d170b88b219604)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 3 57 0x48e289344220b4cb8d34c1501600459601424281300) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 3 58 0x1a9240820c88148d46092188808da2d94ca664910813)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 3 57 0x450961870071b25a9090833137104dc8186c964c8da) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 3 57 0x41230e10c13242586187104198d82a28c84896db0e0) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 3 57 0x42a208a0822a211b2646e26128d86910a401a408059)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 3 58 0x805a01c0e320066051c0640182592645142c306285a)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 3 57 0x181a61245a90b4dc6e18d064428a4a332365108b709) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 3 58 0x212948432538410932608dc4039133138a0202084824)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 3 57 0x12600d404989c5210d48104da25384b4582a04490d0) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 3 57 0x424491360b2d81128d86c309844108a604504803850) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 3 58 0x1b4d468082409092026290b1230d35022c3680694441)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 3 57 0x345880471c7194c20948908613212c82828d281a252)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 3 55 0x617112082dc0212104038e450b70c2548a12c2521) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 3 58 0x1349b2d071a6844d829a0e10648990410246045232e3)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 3 55 0x1094888582636194d08036a044151b72101c6e069c) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 3 56 0x6944c33216608882e42e131a80a4e391805986448b) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 3 58 0x127134c830330b41b8db8196500088822a432425a058)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 3 58 0x192e490164a6242117204e431470c8dc2894144e4442)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 3 57 0x44d45047012d104122021a4c18221246094d24a3219) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 3 58 0x1232065a85348a68b69831121100c09891045c649113)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 3 57 0x408b49168a11b41252382264c0638132a0092122624) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 3 57 0x165085b8d06430c348269384285931c1212cc40a512) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 3 58 0xa2205020820080507020dc8d149980880c2d37240e1)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 3 58 0x1a01a62025444291020b09344b85045a89c04c6d2113)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 3 57 0x44c11024d231949101804404352069860330b60090b) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 3 58 0x120c268100b8514232d846010045282045b80a20470b)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 3 57 0x42243080a132384c09350406028a3183108c144268c) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 3 57 0x448a9122e12c32a488b0cc20a4dc20468448485b8d9) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 3 58 0x2410400862265240b6520548044830192998e20204a3)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 3 58 0x110942a190c8a144a0ca08469051a5238830840a329a)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 3 57 0x104c4816c42602d480b0130a40c330b88324b482659) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 3 58 0x1009c5090542946482e18c13086998e049868c409721)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 3 57 0x470a4239040d430a81911b8426144e210022200c41a) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 3 57 0x22d142324a2e22a28c46e444828370c6844e36c4312) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 3 56 0x26152041b88c64460b72142448a68a28c448241658)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 3 58 0x80d98948c22e481c48861c2186dc50a25b42431141b)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 3 57 0x171109212451850440b1044d38438021004a06dc6cc) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 3 58 0xc41991990961a88049c7010ca0d068482004969408a)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 3 57 0x125c4048d91122d242030b64821130b44c0530c9613) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 3 57 0x48e265c1222d18ca8592e311a6434616596c26c42a4) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 3 58 0x90d851a0648e44e21216e184088a0c24a2253323901)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 3 58 0x2081a4088e43126486082a09206804d85248c2020510)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 3 53 0x169a4a350a2ca452449291003914108244309650) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 3 57 0x100332064a4c44c35206c92914dc28c4442021028cc)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 3 57 0x12e46dc92184928c30b89c4108d391982190912205c) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 3 54 0xa2e20580d92d440a10240c08b8484d369b412489) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 3 58 0x87244ca00890a8916610428da24b20931c0d18d02d1)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 3 58 0x1a3201042c329390011949005021a60a8c23220532c0)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 3 57 0x17087204c92d90186c38d18d85246184936c9910514) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 3 57 0x41236982d96e37020417244197216144da0808e3458)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 3 57 0x42598dc24c81888c6942847044a248c45166269c618) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 3 56 0x8d180c8233038cb11161421800291b0d2522283611) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 3 58 0x2050390264440140a10c91a3212814a001b213312491)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 3 58 0x1c25064932111b0a10c14210136514585241026e0803)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 3 57 0x128b50850a2d120190910c4835100c16538a4053612) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 3 58 0x108cc86184832441a68a31109a2e250864301b31124b)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 3 57 0x461b4d884902164469021a61b29c4d125251151c0dc) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 3 57 0x248100930c6d484a8a13116503009145238998242e3) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (encodedSized 8 3 58 0x112d16980ca28361441b82061190c71c522649892488)
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 3 58 0x84941018c366190c4a28cb81a10050408261b322292)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 3 57 0x12842516548808821239028884da2e4691322208109) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 3 58 0x93218c049104461989148961b060861081113501909)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 3 57 0x120380b84a2526434db88169b70129c6db7124996e2) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 3 57 0x47010c410880810a28c3128d99116c12d101c011084) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
def R32 : Digits := (encodedSized 8 3 58 0xc7186cb8d008a68c84a88945028409849b51b4d08da)
theorem u32 : PowerClaim 5 F R31 1 R31 := powOneStep 5 _ _
def r32_2 : Digits := (encodedSized 8 3 57 0x40c870371891820a50a01808991a609464260284291)
theorem p32_2 : PowerClaim 5 F R31 2 r32_2 := by
  exact mulStep 5 F R31 R31 r32_2 (encodedSized 8 3 57 0x46c86e069b86006160482024a8ca4895210c95006c1) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 8 3 58 0x1a69148492471989201000c31269061b2904e4821649)
theorem p32_4 : PowerClaim 5 F R31 4 r32_4 := by
  exact mulStep 5 F r32_2 r32_2 r32_4 (encodedSized 8 3 55 0x488dc4514986a22e224071184a2012e1702644910) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
theorem p32_5 : PowerClaim 5 F R31 5 R32 := by
  exact mulStep 5 F r32_4 R31 R32 (encodedSized 8 3 57 0x171900a24092125b6cc48a2d880950c9103182986da) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
theorem frob32 : FrobClaim 5 F 32 R32 :=
  powerStepAt 5 F R31 R32 31 32 (by decide) frob31 p32_5
def R33 : Digits := (encodedSized 8 3 58 0x186cc51850c0016606c200b4144a161a8200904cb441)
theorem u33 : PowerClaim 5 F R32 1 R32 := powOneStep 5 _ _
def r33_2 : Digits := (encodedSized 8 3 58 0x216128dc91868b44c2124886c08c229b249008313624)
theorem p33_2 : PowerClaim 5 F R32 2 r33_2 := by
  exact mulStep 5 F R32 R32 r33_2 (encodedSized 8 3 57 0x18640016c32940da4d302109100c88350864841b610) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 8 3 57 0x470a69390228830865c90982050b9004a452006110c)
theorem p33_4 : PowerClaim 5 F R32 4 r33_4 := by
  exact mulStep 5 F r33_2 r33_2 r33_4 (encodedSized 8 3 57 0x190c09845389a84445a1198c068b24b0842090434db) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
theorem p33_5 : PowerClaim 5 F R32 5 R33 := by
  exact mulStep 5 F r33_4 R32 R33 (encodedSized 8 3 56 0x8ca71a8d301941a0d15006236190890088d171a903) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
theorem frob33 : FrobClaim 5 F 33 R33 :=
  powerStepAt 5 F R32 R33 32 33 (by decide) frob32 p33_5
def R34 : Digits := (encodedSized 8 3 58 0x1b09220900460260b01300a4a464c7148092098a331b)
theorem u34 : PowerClaim 5 F R33 1 R33 := powOneStep 5 _ _
def r34_2 : Digits := (encodedSized 8 3 58 0x224196004938580d066020a20a2dc4a088a0944c909b)
theorem p34_2 : PowerClaim 5 F R33 2 r34_2 := by
  exact mulStep 5 F R33 R33 r34_2 (encodedSized 8 3 57 0x48a46d98d34442991196180c164064245a0922c0262) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 8 3 58 0x920170c0c130c69a61c60160b4480d19213122116a3)
theorem p34_4 : PowerClaim 5 F R33 4 r34_4 := by
  exact mulStep 5 F r34_2 r34_2 r34_4 (encodedSized 8 3 57 0x148820c8c96d21230c02934e06d39104622588618dc) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
theorem p34_5 : PowerClaim 5 F R33 5 R34 := by
  exact mulStep 5 F r34_4 R33 R34 (encodedSized 8 3 57 0x32892434181214044c29192c904021c294090248860) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
theorem frob34 : FrobClaim 5 F 34 R34 :=
  powerStepAt 5 F R33 R34 33 34 (by decide) frob33 p34_5
def R35 : Digits := (encodedSized 8 3 58 0x2230b81051b3128a36234a124c68988191210c213840)
theorem u35 : PowerClaim 5 F R34 1 R34 := powOneStep 5 _ _
def r35_2 : Digits := (encodedSized 8 3 58 0x2100a69c51a6988db48845952191891a8c02d03128c3)
theorem p35_2 : PowerClaim 5 F R34 2 r35_2 := by
  exact mulStep 5 F R34 R34 r35_2 (encodedSized 8 3 57 0x44542d93147006c30e16992c365a08461c4216c9024) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 8 3 58 0x198c081424a0192d20883199124d04ca52226231b01b)
theorem p35_4 : PowerClaim 5 F R34 4 r35_4 := by
  exact mulStep 5 F r35_2 r35_2 r35_4 (encodedSized 8 3 57 0x180a4c929429181968142049061b1218d3809200804) R34 7 2 2 4 (by decide) p35_2 p35_2 (by decide)
theorem p35_5 : PowerClaim 5 F R34 5 R35 := by
  exact mulStep 5 F r35_4 R34 R35 (encodedSized 8 3 57 0x425125a6c14ca6d060371131411364011c09b621481) R34 7 4 1 5 (by decide) p35_4 u35 (by decide)
theorem frob35 : FrobClaim 5 F 35 R35 :=
  powerStepAt 5 F R34 R35 34 35 (by decide) frob34 p35_5
def R36 : Digits := (encodedSized 8 3 55 0xa44132599118428ca9004814046924a131949c0d8)
theorem u36 : PowerClaim 5 F R35 1 R35 := powOneStep 5 _ _
def r36_2 : Digits := (encodedSized 8 3 58 0x94516488c14a30406208880934a38d28e20d3311454)
theorem p36_2 : PowerClaim 5 F R35 2 r36_2 := by
  exact mulStep 5 F R35 R35 r36_2 (encodedSized 8 3 57 0x150a2244e028a62068285412360b88321364350c264) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 8 3 58 0x233046200a22488580c406209208c6e2862109709089)
theorem p36_4 : PowerClaim 5 F R35 4 r36_4 := by
  exact mulStep 5 F r36_2 r36_2 r36_4 (encodedSized 8 3 57 0x16c26c82918222500096a10a40d38110c14d42e4000) R35 7 2 2 4 (by decide) p36_2 p36_2 (by decide)
theorem p36_5 : PowerClaim 5 F R35 5 R36 := by
  exact mulStep 5 F r36_4 R35 R36 (encodedSized 8 3 57 0x121b44b61445150180309a0d340a224240202050858) R35 7 4 1 5 (by decide) p36_4 u36 (by decide)
theorem frob36 : FrobClaim 5 F 36 R36 :=
  powerStepAt 5 F R35 R36 35 36 (by decide) frob35 p36_5
def R37 : Digits := (encodedSized 8 3 57 0x38044e22c170c8dc8dc4814227039238c324106350c)
theorem u37 : PowerClaim 5 F R36 1 R36 := powOneStep 5 _ _
def r37_2 : Digits := (encodedSized 8 3 58 0x1b41b2828c180c91369b5044c384485212281130c284)
theorem p37_2 : PowerClaim 5 F R36 2 r37_2 := by
  exact mulStep 5 F R36 R36 r37_2 (encodedSized 8 3 51 0x1023226544140d46a212486182144828a492294) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 8 3 58 0x238e149828a50b0114908140100e48608804190086cc)
theorem p37_4 : PowerClaim 5 F R36 4 r37_4 := by
  exact mulStep 5 F r37_2 r37_2 r37_4 (encodedSized 8 3 57 0x44e405486064860041a0427012532624c26c840a0c3) R36 7 2 2 4 (by decide) p37_2 p37_2 (by decide)
theorem p37_5 : PowerClaim 5 F R36 5 R37 := by
  exact mulStep 5 F r37_4 R36 R37 (encodedSized 8 3 54 0x182404594a129a8c06546936e12c964090286200c) R36 7 4 1 5 (by decide) p37_4 u37 (by decide)
theorem frob37 : FrobClaim 5 F 37 R37 :=
  powerStepAt 5 F R36 R37 36 37 (by decide) frob36 p37_5
def R38 : Digits := (encodedSized 8 3 58 0x2261430c0a44122c271069864a8a12122c46e4299002)
theorem u38 : PowerClaim 5 F R37 1 R37 := powOneStep 5 _ _
def r38_2 : Digits := (encodedSized 8 3 58 0x1c8d86801083207246d220209b2638c109a20381a6d4)
theorem p38_2 : PowerClaim 5 F R37 2 r38_2 := by
  exact mulStep 5 F R37 R37 r38_2 (encodedSized 8 3 55 0x11c64390a31c4882838a14c440a20370412384421b) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_4 : Digits := (encodedSized 8 3 56 0x8c33143205036c46db8095084906a3324101094888)
theorem p38_4 : PowerClaim 5 F R37 4 r38_4 := by
  exact mulStep 5 F r38_2 r38_2 r38_4 (encodedSized 8 3 57 0x46d424c2594894da0a492364010c29321411a6608d4) R37 7 2 2 4 (by decide) p38_2 p38_2 (by decide)
theorem p38_5 : PowerClaim 5 F R37 5 R38 := by
  exact mulStep 5 F r38_4 R37 R38 (encodedSized 8 3 54 0x128091136420d285b72164a65a11000a864012852) R37 7 4 1 5 (by decide) p38_4 u38 (by decide)
theorem frob38 : FrobClaim 5 F 38 R38 :=
  powerStepAt 5 F R37 R38 37 38 (by decide) frob37 p38_5
def R39 : Digits := (encodedSized 8 3 58 0x110a48610612c12d491b449842612844859311102904)
theorem u39 : PowerClaim 5 F R38 1 R38 := powOneStep 5 _ _
def r39_2 : Digits := (encodedSized 8 3 58 0x1821828a84c6210d86db80b40a6c98224818cb812222)
theorem p39_2 : PowerClaim 5 F R38 2 r39_2 := by
  exact mulStep 5 F R38 R38 r39_2 (encodedSized 8 3 57 0x141c69220429025b4412012995118d264250a09861b) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_4 : Digits := (encodedSized 8 3 58 0x88598042636800c40e040304b2210246db29a24a214)
theorem p39_4 : PowerClaim 5 F R38 4 r39_4 := by
  exact mulStep 5 F r39_2 r39_2 r39_4 (encodedSized 8 3 57 0x48236000e24a46d169b2e22a20146e250b91290a088) R38 7 2 2 4 (by decide) p39_2 p39_2 (by decide)
theorem p39_5 : PowerClaim 5 F R38 5 R39 := by
  exact mulStep 5 F r39_4 R38 R39 (encodedSized 8 3 57 0x420926208a81252148268389c85141a91a0128582e1) R38 7 4 1 5 (by decide) p39_4 u39 (by decide)
theorem frob39 : FrobClaim 5 F 39 R39 :=
  powerStepAt 5 F R38 R39 38 39 (by decide) frob38 p39_5
def R40 : Digits := (encodedSized 8 3 58 0x1a70c0041082d124a803862209920451014484803663)
theorem u40 : PowerClaim 5 F R39 1 R39 := powOneStep 5 _ _
def r40_2 : Digits := (encodedSized 8 3 58 0x136d045184984164c2a24dc6038dc88b2242d991280a)
theorem p40_2 : PowerClaim 5 F R39 2 r40_2 := by
  exact mulStep 5 F R39 R39 r40_2 (encodedSized 8 3 57 0x470890c61b44a2a20a04206a350a6428424c10886a1) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_4 : Digits := (encodedSized 8 3 58 0x2340b00985c85b4da31b89052012292389a4dc5138cc)
theorem p40_4 : PowerClaim 5 F R39 4 r40_4 := by
  exact mulStep 5 F r40_2 r40_2 r40_4 (encodedSized 8 3 57 0x428b70b65a90b9226da2508a464b1208cb8ca6082d0) R39 7 2 2 4 (by decide) p40_2 p40_2 (by decide)
theorem p40_5 : PowerClaim 5 F R39 5 R40 := by
  exact mulStep 5 F r40_4 R39 R40 (encodedSized 8 3 57 0x361a21a6a45089212d18410d931891910805968160a) R39 7 4 1 5 (by decide) p40_4 u40 (by decide)
theorem frob40 : FrobClaim 5 F 40 R40 :=
  powerStepAt 5 F R39 R40 39 40 (by decide) frob39 p40_5
def R41 : Digits := (encodedSized 8 3 58 0x242e210040b4c04ca24422490000200c2109182c8843)
theorem u41 : PowerClaim 5 F R40 1 R40 := powOneStep 5 _ _
def r41_2 : Digits := (encodedSized 8 3 58 0x186998514500416d888c08484104a2906a0292664084)
theorem p41_2 : PowerClaim 5 F R40 2 r41_2 := by
  exact mulStep 5 F R40 R40 r41_2 (encodedSized 8 3 57 0x42d98192dc45a85211c29a1184d940105a09c70c0c8) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_4 : Digits := (encodedSized 8 3 58 0x940a0986642c95148180812a404c00041425a28b88a)
theorem p41_4 : PowerClaim 5 F R40 4 r41_4 := by
  exact mulStep 5 F r41_2 r41_2 r41_4 (encodedSized 8 3 57 0x48980c22c10cc4586238a20626002428cc608249821) R40 7 2 2 4 (by decide) p41_2 p41_2 (by decide)
theorem p41_5 : PowerClaim 5 F R40 5 R41 := by
  exact mulStep 5 F r41_4 R40 R41 (encodedSized 8 3 57 0x371a4498032c14634d14514582e12616d291c71b0c2) R40 7 4 1 5 (by decide) p41_4 u41 (by decide)
theorem frob41 : FrobClaim 5 F 41 R41 :=
  powerStepAt 5 F R40 R41 40 41 (by decide) frob40 p41_5
def R42 : Digits := (encodedSized 8 3 58 0x1b02125a0a360a2038524cc5088980da91a10068011b)
theorem u42 : PowerClaim 5 F R41 1 R41 := powOneStep 5 _ _
def r42_2 : Digits := (encodedSized 8 3 58 0x112996da5048830db72231210a0822dc2908e330c242)
theorem p42_2 : PowerClaim 5 F R41 2 r42_2 := by
  exact mulStep 5 F R41 R41 r42_2 (encodedSized 8 3 57 0x168461806409c8946d96896c86e02e26a31106cc0e3) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_4 : Digits := (encodedSized 8 3 58 0x228d28432518d30d160c1130912a10db70404a6d02d4)
theorem p42_4 : PowerClaim 5 F R41 4 r42_4 := by
  exact mulStep 5 F r42_2 r42_2 r42_4 (encodedSized 8 3 57 0x46d330b32062361c8cc84180c4918a36e46e38c8210) R41 7 2 2 4 (by decide) p42_2 p42_2 (by decide)
theorem p42_5 : PowerClaim 5 F R41 5 R42 := by
  exact mulStep 5 F r42_4 R41 R42 (encodedSized 8 3 57 0x10c94db11124b0982406240d84422cc68c4c48040c1) R41 7 4 1 5 (by decide) p42_4 u42 (by decide)
theorem frob42 : FrobClaim 5 F 42 R42 :=
  powerStepAt 5 F R41 R42 41 42 (by decide) frob41 p42_5
def R43 : Digits := (encodedSized 8 3 57 0x410021a08a0dc20b84021c0e05012210a08e425a714)
theorem u43 : PowerClaim 5 F R42 1 R42 := powOneStep 5 _ _
def r43_2 : Digits := (encodedSized 8 3 58 0x112c48d032144804a24a91c12270100128a524480683)
theorem p43_2 : PowerClaim 5 F R42 2 r43_2 := by
  exact mulStep 5 F R42 R42 r43_2 (encodedSized 8 3 57 0x444201a24b2014d865b2a06940ca8e170c210662524) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_4 : Digits := (encodedSized 8 3 58 0x216032d93142606c090228b9024dc8243088208c850a)
theorem p43_4 : PowerClaim 5 F R42 4 r43_4 := by
  exact mulStep 5 F r43_2 r43_2 r43_4 (encodedSized 8 3 57 0x46ca71066220484c44221a8c86c40646228d08898c3) R42 7 2 2 4 (by decide) p43_2 p43_2 (by decide)
theorem p43_5 : PowerClaim 5 F R42 5 R43 := by
  exact mulStep 5 F r43_4 R42 R43 (encodedSized 8 3 57 0x25014112002946da7220522a44983000da45b6920d3) R42 7 4 1 5 (by decide) p43_4 u43 (by decide)
theorem frob43 : FrobClaim 5 F 43 R43 :=
  powerStepAt 5 F R42 R43 42 43 (by decide) frob42 p43_5
def R44 : Digits := (encodedSized 8 3 58 0x2368484891a0c94c489b25310c2a40a42608422594a1)
theorem u44 : PowerClaim 5 F R43 1 R43 := powOneStep 5 _ _
def r44_2 : Digits := (encodedSized 8 3 58 0x810c72309269910a24884025820b45a4986882ca412)
theorem p44_2 : PowerClaim 5 F R43 2 r44_2 := by
  exact mulStep 5 F R43 R43 r44_2 (encodedSized 8 3 55 0x4b8097126c888151380c4cc8222da8214e06cc2e1) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_4 : Digits := (encodedSized 8 3 58 0x986020240309b2d951905888c72348a6a221940b851)
theorem p44_4 : PowerClaim 5 F R43 4 r44_4 := by
  exact mulStep 5 F r44_2 r44_2 r44_4 (encodedSized 8 3 57 0x12422482c95030c38946da4c900c0192e3653481642) R43 7 2 2 4 (by decide) p44_2 p44_2 (by decide)
theorem p44_5 : PowerClaim 5 F R43 5 R44 := by
  exact mulStep 5 F r44_4 R43 R44 (encodedSized 8 3 56 0x8d82188a165291c84044b4238098ca259222262902) R43 7 4 1 5 (by decide) p44_4 u44 (by decide)
theorem frob44 : FrobClaim 5 F 44 R44 :=
  powerStepAt 5 F R43 R44 43 44 (by decide) frob43 p44_5
def R45 : Digits := (encodedSized 8 3 57 0x401c10245a06430104c4248034127082d224c0a2120)
theorem u45 : PowerClaim 5 F R44 1 R44 := powOneStep 5 _ _
def r45_2 : Digits := (encodedSized 8 3 58 0x1412150b0e424a68250048b9106a04a36e4303503282)
theorem p45_2 : PowerClaim 5 F R44 2 r45_2 := by
  exact mulStep 5 F R44 R44 r45_2 (encodedSized 8 3 57 0x10db30b05b2c10188892a30c46e24083000d0083101) R44 7 1 1 2 (by decide) u45 u45 (by decide)
def r45_4 : Digits := (encodedSized 8 3 56 0x2906c92900886cc0086502e004b25010a4e18d82c3)
theorem p45_4 : PowerClaim 5 F R44 4 r45_4 := by
  exact mulStep 5 F r45_2 r45_2 r45_4 (encodedSized 8 3 57 0x404820b40b64868b24492290104b0e28819230d0314) R44 7 2 2 4 (by decide) p45_2 p45_2 (by decide)
theorem p45_5 : PowerClaim 5 F R44 5 R45 := by
  exact mulStep 5 F r45_4 R44 R45 (encodedSized 8 3 55 0x1020da6db0dc5080526c17224186524114246640da) R44 7 4 1 5 (by decide) p45_4 u45 (by decide)
theorem frob45 : FrobClaim 5 F 45 R45 :=
  powerStepAt 5 F R44 R45 44 45 (by decide) frob44 p45_5
def R46 : Digits := (encodedSized 8 3 58 0x1c00c8d30100d27145130c321c4d08e38c28a385a662)
theorem u46 : PowerClaim 5 F R45 1 R45 := powOneStep 5 _ _
def r46_2 : Digits := (encodedSized 8 3 58 0x86884a20434c04db8882918934136dc6e209c419111)
theorem p46_2 : PowerClaim 5 F R45 2 r46_2 := by
  exact mulStep 5 F R45 R45 r46_2 (encodedSized 8 3 55 0x492e441204051c7220010632440d46206616a4001) R45 7 1 1 2 (by decide) u46 u46 (by decide)
def r46_4 : Digits := (encodedSized 8 3 58 0x1c46321080c08952390865c0c06d228b25830168b45c)
theorem p46_4 : PowerClaim 5 F R45 4 r46_4 := by
  exact mulStep 5 F r46_2 r46_2 r46_4 (encodedSized 8 3 57 0x129341120471990a8542127136433248c36224a111b) R45 7 2 2 4 (by decide) p46_2 p46_2 (by decide)
theorem p46_5 : PowerClaim 5 F R45 5 R46 := by
  exact mulStep 5 F r46_4 R45 R46 (encodedSized 8 3 56 0x4c945128a6dc50810b49c688702494703100064322) R45 7 4 1 5 (by decide) p46_4 u46 (by decide)
theorem frob46 : FrobClaim 5 F 46 R46 :=
  powerStepAt 5 F R45 R46 45 46 (by decide) frob45 p46_5
def R47 : Digits := (encodedSized 8 3 58 0x141210993098518c885b8dc8cb40248829164440c8c1)
theorem u47 : PowerClaim 5 F R46 1 R46 := powOneStep 5 _ _
def r47_2 : Digits := (encodedSized 8 3 58 0x212db4438498196d410b42460a50b69a25950840c201)
theorem p47_2 : PowerClaim 5 F R46 2 r47_2 := by
  exact mulStep 5 F R46 R46 r47_2 (encodedSized 8 3 57 0x471b00001081190266305b0dc11c2a126431931b502) R46 7 1 1 2 (by decide) u47 u47 (by decide)
def r47_4 : Digits := (encodedSized 8 3 57 0x30a060369860a2e00413190834db6948000d8699690)
theorem p47_4 : PowerClaim 5 F R46 4 r47_4 := by
  exact mulStep 5 F r47_2 r47_2 r47_4 (encodedSized 8 3 57 0x18c40628538891083244a041a8882403182186506a4) R46 7 2 2 4 (by decide) p47_2 p47_2 (by decide)
theorem p47_5 : PowerClaim 5 F R46 5 R47 := by
  exact mulStep 5 F r47_4 R46 R47 (encodedSized 8 3 56 0x8514c852330c6c08a00243228992548cc51c0e3621) R46 7 4 1 5 (by decide) p47_4 u47 (by decide)
theorem frob47 : FrobClaim 5 F 47 R47 :=
  powerStepAt 5 F R46 R47 46 47 (by decide) frob46 p47_5
def R48 : Digits := (encodedSized 8 3 58 0x140cb41b51b2c922325841005a84368b8db41c252524)
theorem u48 : PowerClaim 5 F R47 1 R47 := powOneStep 5 _ _
def r48_2 : Digits := (encodedSized 8 3 58 0x1084244c8cc4e08e329b31229c6418e26c3450511012)
theorem p48_2 : PowerClaim 5 F R47 2 r48_2 := by
  exact mulStep 5 F R47 R47 r48_2 (encodedSized 8 3 57 0x40482a32626494d949b92221844a91a04a6ca901441) R47 7 1 1 2 (by decide) u48 u48 (by decide)
def r48_4 : Digits := (encodedSized 8 3 58 0x2381b06231205a2030138a48402db8d321411088a800)
theorem p48_4 : PowerClaim 5 F R47 4 r48_4 := by
  exact mulStep 5 F r48_2 r48_2 r48_4 (encodedSized 8 3 57 0x481c0d831c90812090821300c0443082944e20e30c1) R47 7 2 2 4 (by decide) p48_2 p48_2 (by decide)
theorem p48_5 : PowerClaim 5 F R47 5 R48 := by
  exact mulStep 5 F r48_4 R47 R48 (encodedSized 8 3 57 0x300190164c8da82071a0496c26046e190021108260c) R47 7 4 1 5 (by decide) p48_4 u48 (by decide)
theorem frob48 : FrobClaim 5 F 48 R48 :=
  powerStepAt 5 F R47 R48 47 48 (by decide) frob47 p48_5
def R49 : Digits := (encodedSized 8 3 58 0x124234d31086cc8202518a429a6812506a05244e34ca)
theorem u49 : PowerClaim 5 F R48 1 R48 := powOneStep 5 _ _
def r49_2 : Digits := (encodedSized 8 3 58 0x240220604096884a30806888d108c06248152224b8d3)
theorem p49_2 : PowerClaim 5 F R48 2 r49_2 := by
  exact mulStep 5 F R48 R48 r49_2 (encodedSized 8 3 57 0x405122211b4db2546586d128051360b6e06c300b68a) R48 7 1 1 2 (by decide) u49 u49 (by decide)
def r49_4 : Digits := (encodedSized 8 3 58 0x1b3146236c20192190602c34626cb85a00a602054044)
theorem p49_4 : PowerClaim 5 F R48 4 r49_4 := by
  exact mulStep 5 F r49_2 r49_2 r49_4 (encodedSized 8 3 57 0x17048802119148636dc8236445206530239206088d8) R48 7 2 2 4 (by decide) p49_2 p49_2 (by decide)
theorem p49_5 : PowerClaim 5 F R48 5 R49 := by
  exact mulStep 5 F r49_4 R48 R49 (encodedSized 8 3 57 0x18c02242c94db8822e168c8cb4e06a00c12832e3119) R48 7 4 1 5 (by decide) p49_4 u49 (by decide)
theorem frob49 : FrobClaim 5 F 49 R49 :=
  powerStepAt 5 F R48 R49 48 49 (by decide) frob48 p49_5
def R50 : Digits := (encodedSized 8 3 58 0x194247082440a04a03188884028e464364b0236996db)
theorem u50 : PowerClaim 5 F R49 1 R49 := powOneStep 5 _ _
def r50_2 : Digits := (encodedSized 8 3 58 0xc66129c4c00498134d985a84328c2a00241096c2461)
theorem p50_2 : PowerClaim 5 F R49 2 r50_2 := by
  exact mulStep 5 F R49 R49 r50_2 (encodedSized 8 3 57 0x450c6118da6496c87191232242cb89465c64148480a) R49 7 1 1 2 (by decide) u50 u50 (by decide)
def r50_4 : Digits := (encodedSized 8 3 58 0xb60a4430514180c80934d430a81b00380a89070961a)
theorem p50_4 : PowerClaim 5 F R49 4 r50_4 := by
  exact mulStep 5 F r50_2 r50_2 r50_4 (encodedSized 8 3 57 0x18598db2132a02d202081c32241c4da4534106c06d9) R49 7 2 2 4 (by decide) p50_2 p50_2 (by decide)
theorem p50_5 : PowerClaim 5 F R49 5 R50 := by
  exact mulStep 5 F r50_4 R49 R50 (encodedSized 8 3 57 0x211b0c90494e40d04a125b0d441368148a41c2980d4) R49 7 4 1 5 (by decide) p50_4 u50 (by decide)
theorem frob50 : FrobClaim 5 F 50 R50 :=
  powerStepAt 5 F R49 R50 49 50 (by decide) frob49 p50_5
def R51 : Digits := (encodedSized 8 3 58 0xb2a425401a8882c324b0c06536640814406604c028b)
theorem u51 : PowerClaim 5 F R50 1 R50 := powOneStep 5 _ _
def r51_2 : Digits := (encodedSized 8 3 58 0x96d150a9024524c904404a8d24886882d409310c863)
theorem p51_2 : PowerClaim 5 F R50 2 r51_2 := by
  exact mulStep 5 F R50 R50 r51_2 (encodedSized 8 3 57 0x40c884c64a2d98c80182d13196c06486da66029805c) R50 7 1 1 2 (by decide) u51 u51 (by decide)
def r51_4 : Digits := (encodedSized 8 3 57 0x125249488081382145892411b8a04024a02122e180b)
theorem p51_4 : PowerClaim 5 F R50 4 r51_4 := by
  exact mulStep 5 F r51_2 r51_2 r51_4 (encodedSized 8 3 57 0x161c2846983023222c91044a32d16014dc8c88204e4) R50 7 2 2 4 (by decide) p51_2 p51_2 (by decide)
theorem p51_5 : PowerClaim 5 F R50 5 R51 := by
  exact mulStep 5 F r51_4 R50 R51 (encodedSized 8 3 56 0x6986980548528616e488b51851270184b9124cc04c) R50 7 4 1 5 (by decide) p51_4 u51 (by decide)
theorem frob51 : FrobClaim 5 F 51 R51 :=
  powerStepAt 5 F R50 R51 50 51 (by decide) frob50 p51_5
def R52 : Digits := (encodedSized 8 3 57 0x45106da6db31a24989025a8cc45b2806002824c4854)
theorem u52 : PowerClaim 5 F R51 1 R51 := powOneStep 5 _ _
def r52_2 : Digits := (encodedSized 8 3 58 0x1a10200940c10a9014dc6894548102522a48d96e000b)
theorem p52_2 : PowerClaim 5 F R51 2 r52_2 := by
  exact mulStep 5 F R51 R51 r52_2 (encodedSized 8 3 57 0x14e18e364c009841612703002103859894089719054) R51 7 1 1 2 (by decide) u52 u52 (by decide)
def r52_4 : Digits := (encodedSized 8 3 57 0x19024234426e20c24020502420800cc6e388351c800)
theorem p52_4 : PowerClaim 5 F R51 4 r52_4 := by
  exact mulStep 5 F r52_2 r52_2 r52_4 (encodedSized 8 3 57 0x421926441285905448048369181b0402cc703044291) R51 7 2 2 4 (by decide) p52_2 p52_2 (by decide)
theorem p52_5 : PowerClaim 5 F R51 5 R52 := by
  exact mulStep 5 F r52_4 R51 R52 (encodedSized 8 3 56 0x2c48e289081281c02151a8e48e148a052049242264) R51 7 4 1 5 (by decide) p52_4 u52 (by decide)
theorem frob52 : FrobClaim 5 F 52 R52 :=
  powerStepAt 5 F R51 R52 51 52 (by decide) frob51 p52_5
def R53 : Digits := (encodedSized 8 3 58 0xc69a06151b6240a041a0006246d8124322450488400)
theorem u53 : PowerClaim 5 F R52 1 R52 := powOneStep 5 _ _
def r53_2 : Digits := (encodedSized 8 3 58 0xa6510618ca51381a06389848c8ca5240c88c151c044)
theorem p53_2 : PowerClaim 5 F R52 2 r53_2 := by
  exact mulStep 5 F R52 R52 r53_2 (encodedSized 8 3 55 0x532596dc0132c311c8e11098a10c971105c8c071b) R52 7 1 1 2 (by decide) u53 u53 (by decide)
def r53_4 : Digits := (encodedSized 8 3 57 0x350a0d485968a2ca91b4524d360409490b29024c508)
theorem p53_4 : PowerClaim 5 F R52 4 r53_4 := by
  exact mulStep 5 F r53_2 r53_2 r53_4 (encodedSized 8 3 57 0x10016e220921a10b3120588892490e448388b0940dc) R52 7 2 2 4 (by decide) p53_2 p53_2 (by decide)
theorem p53_5 : PowerClaim 5 F R52 5 R53 := by
  exact mulStep 5 F r53_4 R52 R53 (encodedSized 8 3 55 0x8b2215189138d350b6218a48588640c0110480408) R52 7 4 1 5 (by decide) p53_4 u53 (by decide)
theorem frob53 : FrobClaim 5 F 53 R53 :=
  powerStepAt 5 F R52 R53 52 53 (by decide) frob52 p53_5
def R54 : Digits := (encodedSized 8 3 58 0xa4038c86d20830a08e02586912a40d89114cb88c292)
theorem u54 : PowerClaim 5 F R53 1 R53 := powOneStep 5 _ _
def r54_2 : Digits := (encodedSized 8 3 58 0xa10030b0d402245181b2016da6210d308a114118662)
theorem p54_2 : PowerClaim 5 F R53 2 r54_2 := by
  exact mulStep 5 F R53 R53 r54_2 (encodedSized 8 3 57 0x184445124c48991126049905c01360400a662124402) R53 7 1 1 2 (by decide) u54 u54 (by decide)
def r54_4 : Digits := (encodedSized 8 3 58 0x184096110406d191306084310101a2500da6800a48da)
theorem p54_4 : PowerClaim 5 F R53 4 r54_4 := by
  exact mulStep 5 F r54_2 r54_2 r54_4 (encodedSized 8 3 57 0x111b6d31146a28da0988e128865126424a8da4d968b) R53 7 2 2 4 (by decide) p54_2 p54_2 (by decide)
theorem p54_5 : PowerClaim 5 F R53 5 R54 := by
  exact mulStep 5 F r54_4 R53 R54 (encodedSized 8 3 57 0x30590a12894995084202d41001204002a182005b41a) R53 7 4 1 5 (by decide) p54_4 u54 (by decide)
theorem frob54 : FrobClaim 5 F 54 R54 :=
  powerStepAt 5 F R53 R54 53 54 (by decide) frob53 p54_5
def R55 : Digits := (encodedSized 8 3 58 0x88e30194510d80d881b8c13134d366365c6846da4d0)
theorem u55 : PowerClaim 5 F R54 1 R54 := powOneStep 5 _ _
def r55_2 : Digits := (encodedSized 8 3 58 0x1a68c49184c2c348388984a31b20182128b2422c06dc)
theorem p55_2 : PowerClaim 5 F R54 2 r55_2 := by
  exact mulStep 5 F R54 R54 r55_2 (encodedSized 8 3 57 0x10d00844a28e34949012132643244988a0823108840) R54 7 1 1 2 (by decide) u55 u55 (by decide)
def r55_4 : Digits := (encodedSized 8 3 58 0x1c2a36d05193121030218080814412a4108801853460)
theorem p55_4 : PowerClaim 5 F R54 4 r55_4 := by
  exact mulStep 5 F r55_2 r55_2 r55_4 (encodedSized 8 3 57 0x42c945288b2c165b4e288120442445088a8130a4694) R54 7 2 2 4 (by decide) p55_2 p55_2 (by decide)
theorem p55_5 : PowerClaim 5 F R54 5 R55 := by
  exact mulStep 5 F r55_4 R54 R55 (encodedSized 8 3 57 0x36db0d362105b30291192105a8ca9084d94a380a220) R54 7 4 1 5 (by decide) p55_4 u55 (by decide)
theorem frob55 : FrobClaim 5 F 55 R55 :=
  powerStepAt 5 F R54 R55 54 55 (by decide) frob54 p55_5
def R56 : Digits := (encodedSized 8 3 57 0x20cc0591242824894d366125c8949024c18a07020a1)
theorem u56 : PowerClaim 5 F R55 1 R55 := powOneStep 5 _ _
def r56_2 : Digits := (encodedSized 8 3 58 0x2345c4636e00d86cb2092240822418919128594600c3)
theorem p56_2 : PowerClaim 5 F R55 2 r56_2 := by
  exact mulStep 5 F R55 R55 r56_2 (encodedSized 8 3 57 0x13088594cb70b29c4d265b91c6c88123000598d96a3) R55 7 1 1 2 (by decide) u56 u56 (by decide)
def r56_4 : Digits := (encodedSized 8 3 58 0x102a448c86384900166330a6424086d8200811254283)
theorem p56_4 : PowerClaim 5 F R55 4 r56_4 := by
  exact mulStep 5 F r56_2 r56_2 r56_4 (encodedSized 8 3 57 0x100c8610c20190417149146192838d98432cb4524d4) R55 7 2 2 4 (by decide) p56_2 p56_2 (by decide)
theorem p56_5 : PowerClaim 5 F R55 5 R56 := by
  exact mulStep 5 F r56_4 R55 R56 (encodedSized 8 3 57 0x244a8020cc0d98842134039088040e01218a46646c9) R55 7 4 1 5 (by decide) p56_4 u56 (by decide)
theorem frob56 : FrobClaim 5 F 56 R56 :=
  powerStepAt 5 F R55 R56 55 56 (by decide) frob55 p56_5
def R57 : Digits := (encodedSized 8 3 58 0x1b11341c8c30210032e420c40c8dc08104a88a21b884)
theorem u57 : PowerClaim 5 F R56 1 R56 := powOneStep 5 _ _
def r57_2 : Digits := (encodedSized 8 3 58 0x2164890a60829c6644e429251a61c6490cb25b49b659)
theorem p57_2 : PowerClaim 5 F R56 2 r57_2 := by
  exact mulStep 5 F R56 R56 r57_2 (encodedSized 8 3 55 0x12190c8d38116dc90c90c2c3618904242318102040) R56 7 1 1 2 (by decide) u57 u57 (by decide)
def r57_4 : Digits := (encodedSized 8 3 58 0x1920361c8002634c409c4e452332328a08429468320c)
theorem p57_4 : PowerClaim 5 F R56 4 r57_4 := by
  exact mulStep 5 F r57_2 r57_2 r57_4 (encodedSized 8 3 57 0x192106064c02180948a69a0d80608d19086921048a3) R56 7 2 2 4 (by decide) p57_2 p57_2 (by decide)
theorem p57_5 : PowerClaim 5 F R56 5 R57 := by
  exact mulStep 5 F r57_4 R56 R57 (encodedSized 8 3 56 0x2e18998106a120a52241a299813483440123514918) R56 7 4 1 5 (by decide) p57_4 u57 (by decide)
theorem frob57 : FrobClaim 5 F 57 R57 :=
  powerStepAt 5 F R56 R57 56 57 (by decide) frob56 p57_5
def R58 : Digits := (Digits.leaf [0, 1])
theorem u58 : PowerClaim 5 F R57 1 R57 := powOneStep 5 _ _
def r58_2 : Digits := (encodedSized 8 3 58 0x1a81842361062062166308852344009929a0e0414248)
theorem p58_2 : PowerClaim 5 F R57 2 r58_2 := by
  exact mulStep 5 F R57 R57 r58_2 (encodedSized 8 3 57 0x44633043108a389301860a0db29349a50141a21c89c) R57 7 1 1 2 (by decide) u58 u58 (by decide)
def r58_4 : Digits := (encodedSized 8 3 58 0xa0208113136dc4d84102606a04a41234d44d9250012)
theorem p58_4 : PowerClaim 5 F R57 4 r58_4 := by
  exact mulStep 5 F r58_2 r58_2 r58_4 (encodedSized 8 3 57 0x43208c80a26dc08889a06210c0db51922188891289a) R57 7 2 2 4 (by decide) p58_2 p58_2 (by decide)
theorem p58_5 : PowerClaim 5 F R57 5 R58 := by
  exact mulStep 5 F r58_4 R57 R58 (encodedSized 8 3 57 0x34c189a6c10ca71b2098db31a2803022040048242a2) R57 7 4 1 5 (by decide) p58_4 u58 (by decide)
theorem frob58 : FrobClaim 5 F 58 R58 :=
  powerStepAt 5 F R57 R58 57 58 (by decide) frob57 p58_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 3 58 0x183184980c228250a2222024cb1116422483032890a3) (Digits.leaf [1, 1, 4, 3, 3]) (encoded 8 3 0x1ba7c6a22a45249ac24021c8da72d2529a6910042527841) (encoded 4 1 0x840004) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 5 F 2 := by
  refine ⟨coprimeStep 5 2 F R2 (encodedSized 8 2 26 0x8000000000000000020) (encodedSized 8 3 57 0x36d825842291321321951261966168404c62245a919) (encoded 8 2 0x6606140a28826900a1) (encoded 32 4 0x2094481a4e65218c5b9927c5f29cdee64650935f16c1af6c5af941f19b62e6c58f8b210a31aa5b56b5b107408852088000861) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime29 : FrobCoprime 5 F 29 := by
  refine ⟨coprimeStep 5 29 F R29 (encodedSized 8 3 58 0x87244ca00890a8916610428da24b20931c0d18d02c9) (encodedSized 8 3 58 0xa04232210b20c6a402441924892468924140985c6c8) (encoded 8 3 0x165a6644612639227214c14e320309a7144c0319911) (encoded 32 4 0x2200c251186108c220108a420e722045198a4198cb2bce00000122170a9d65594a5000438258c6a169180011918b3156510442180063a0850840429ca428c20000001988329041) (encoded 16 4 0x1120000000000000000000000000081000000000000000000000001000000001413100000000) frob29 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 58 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 58 (by decide) (by decide) (by decide) R58 frob58 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 29 at hle
  change d ∣ 58 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he29 : d = 29
  · subst d; exact coprime29
  interval_cases d <;> norm_num at *
end Factor147
