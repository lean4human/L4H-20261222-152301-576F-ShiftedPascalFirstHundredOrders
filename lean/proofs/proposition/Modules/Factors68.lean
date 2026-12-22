import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor202
def F : Digits := (encodedSized 2 2 19 0x7994b)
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
def R5 : Digits := (encodedSized 2 1 15 0x6030)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 15 0x6790) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 17 0x1e4d1)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 11 0x7e7) 5 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 1 16 0x9f56)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 15 0x7995) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 18 0x2b51b)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 1 13 0x199d) 5 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 18 0x39cb0)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 17 0x1865b) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 17 0x198b4)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 17 0x1e04c) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 17 0x14fde)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 1 15 0x7e0a) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 17 0x13e35)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 1 15 0x61f7) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 18 0x23ef0)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 1 15 0x6677) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 18 0x38e11)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 17 0x19fa7) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 17 0x1f0af)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 17 0x1e02a) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 18 0x268e9)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 1 15 0x79f4) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 18 0x2f2f3)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 17 0x199be) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (Digits.leaf [0, 1])
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 17 0x18025) 6 17 18 (by decide) frob17 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 17 0x14463) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 0 0x84) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 18 0x32252) (Digits.leaf [1, 1, 0, 1]) (encoded 2 2 0xd9a5b) (encoded 2 1 0x420) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 1 16 0xeb03) (encoded 2 0 0x25) (encoded 2 2 0x162969) (encoded 2 1 0x200) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 2 17 0x1e4d3) (encodedSized 2 2 18 0x28acd) (encoded 2 1 0xa332) (encoded 2 2 0x4100020) (encoded 2 2 0x46a4c8) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 2 18 0x39cb2) (encodedSized 2 1 13 0x147f) (encoded 2 1 0xbbd) (encoded 2 2 0x7980109) (encoded 2 2 0x32080) frob9 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 18 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 18 (by decide) (by decide) (by decide) R18 frob18 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 9 at hle
  change d ∣ 18 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he9 : d = 9
  · subst d; exact coprime9
  interval_cases d <;> norm_num at *
end Factor202

namespace Factor203
def F : Digits := (encodedSized 2 2 19 0x7ce83)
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
def R5 : Digits := (encodedSized 2 2 17 0x1e3dd)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 15 0x63cb) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 18 0x2b34c)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 15 0x7c8b) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 18 0x20f06)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 17 0x19632) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 1 16 0xb442)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 17 0x18f32) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 1 14 0x272c)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 13 0x1918) 5 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 18 0x2b2c8)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 9 0x188) 5 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 18 0x34f16)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 17 0x19632) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 18 0x22adb)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 17 0x1eac5) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 17 0x19d08)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 17 0x18ebb) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 18 0x2978c)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 1 15 0x7b44) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 18 0x2271d)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 17 0x197bb) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 18 0x2f63e)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 17 0x18ea5) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 1 16 0xc14c)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 17 0x19008) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (Digits.leaf [0, 1])
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 1 13 0x1ece) 5 17 18 (by decide) frob17 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 17 0x15d3f) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x307c) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 18 0x3023e) (Digits.leaf [1, 1, 0, 1]) (encoded 2 2 0xfdc03) (encoded 2 0 0x60) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 1 11 0x7c1) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x100) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 2 18 0x2b34e) (encodedSized 2 2 18 0x2e6fa) (encoded 2 2 0x1a5bb) (encoded 2 3 0x283024003) (encoded 2 2 0x532c0) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 1 14 0x272e) (encodedSized 2 1 14 0x3f49) (encoded 2 1 0x135) (Digits.leaf [1]) (encoded 4 2 0x40119510000) frob9 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 18 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 18 (by decide) (by decide) (by decide) R18 frob18 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 9 at hle
  change d ∣ 18 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he9 : d = 9
  · subst d; exact coprime9
  interval_cases d <;> norm_num at *
end Factor203

namespace Factor204
def F : Digits := (encodedSized 4 2 22 0x68a269a501a)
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
def R3 : Digits := (encodedSized 4 2 21 0x19549169246)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 2 2 19 0x40000)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf []) R2 5 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf [2, 2, 0, 0, 2, 1, 1]) R2 5 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 2 20 0xa02a0422a4)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 2 21 0x2a8a6888a02)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 2 20 0x6261195265) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 20 0xa02656a292) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 2 20 0x824aa04219)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 2 21 0x1a90415801a)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 2 18 0x4a911a022) R4 6 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 2 19 0x2842940289) R4 6 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 2 19 0x2869454085)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 2 21 0x2a2408158a9)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 2 18 0x5a1549154) R5 6 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 2 19 0x1956056260) R5 6 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 2 21 0x16019602601)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 2 19 0x1a05a8989a)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 1 16 0x48299069) R6 6 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 1 16 0xa1592922) R6 6 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 2 21 0x22821426546)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 2 21 0x2a0205686a5)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 2 20 0x4126451494) R7 6 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 2 20 0x85a20a2a49) R7 6 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 2 20 0x6586542192)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 2 21 0x16805609859)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 2 20 0x55409194a4) R8 6 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 2 20 0x9096809a24) R8 6 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 2 21 0x15004624840)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 2 20 0x9a12688401)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 2 18 0x6200455a0) R9 6 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 2 18 0x919852019) R9 6 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 2 21 0x12524522a94)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 2 21 0x22000842964)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 2 20 0x4419450954) R10 6 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 2 20 0x9511661904) R10 6 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 2 21 0x264000a9a46)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 2 21 0x2840401541a)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 2 20 0x50505451a2) R11 6 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 2 20 0x9466864992) R11 6 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 2 21 0x24119a66545)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 2 21 0x25604812206)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 2 20 0x6190415619) R12 6 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 2 20 0x65a0849820) R12 6 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 2 21 0x29921814296)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 2 21 0x245a12a2565)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 2 20 0x64222a28a8) R13 6 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 2 20 0x6624946155) R13 6 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 2 21 0x19829929011)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 2 21 0x10665a485a1)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 2 20 0x40a0699a98) R14 6 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 2 20 0x9469858612) R14 6 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 2 21 0x19661916044)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 2 21 0x209a66060a9)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 2 20 0x6195998018) R15 6 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 2 20 0x8504064262) R15 6 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 2 21 0x146606998a6)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 2 21 0x15614a92881)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 2 20 0x6228915219) R16 6 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 2 20 0x50212a4a86) R16 6 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 2 20 0xa409a191a1)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 2 21 0x2565909a586)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 2 20 0x49450522a9) R17 6 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 2 20 0xa058a61098) R17 6 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 1 16 0x91a52285)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 2 21 0x2a516a98994)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 2 18 0x41264090a) R18 6 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 2 19 0x1251191299) R18 6 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 2 20 0x412a254554)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 2 20 0x4192a69516)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 1 10 0x65605) R19 5 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 1 14 0x8a69981) R19 6 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (Digits.leaf [0, 1])
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 2 20 0x5a409a40aa)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 2 18 0x5a9861802) R20 6 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 2 18 0x692089688) R20 6 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 2 21 0x222aa610040) (Digits.leaf [1, 2, 2]) (encoded 4 2 0x2620167a40b9) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 3 F 3 := by
  refine ⟨coprimeStep 3 3 F R3 (encodedSized 4 2 21 0x19549169242) (encodedSized 4 2 21 0x21420a50298) (encoded 4 2 0x8962501695) (encoded 8 3 0x42492a4b0ea68a60a65c000049241) (encoded 4 1 0x164000) frob3 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 3 F 7 := by
  refine ⟨coprimeStep 3 7 F R7 (encodedSized 4 2 21 0x16019602609) (encodedSized 4 2 21 0x12059896994) (encoded 4 2 0x66a65a4905) (encoded 8 3 0x252b1c777db46e52db040000000009) (encoded 4 0 0x9140) frob7 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 21 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 21 (by decide) (by decide) (by decide) R21 frob21 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 10 at hle
  change d ∣ 21 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he7 : d = 7
  · subst d; exact coprime7
  interval_cases d <;> norm_num at *
end Factor204
