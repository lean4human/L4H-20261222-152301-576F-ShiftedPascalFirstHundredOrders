import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor157
def F : Digits := (encodedSized 2 2 21 0x156251)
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
def R5 : Digits := (encodedSized 2 2 18 0x3b274)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 13 0x1434) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 19 0x49f2d)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 15 0x41ad) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 19 0x74c6f)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 17 0x1465e) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 20 0x904b5)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 17 0x106e0) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 17 0x1f1a9)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 19 0x51938) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 20 0xa641f)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 13 0x103e) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 19 0x71caa)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 19 0x55ccf) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 20 0xf9b43)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 17 0x107b7) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 20 0x82553)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 19 0x40fb6) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 20 0xda699)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 19 0x50d5c) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 20 0xf2987)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 19 0x45f26) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 17 0x184da)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 19 0x40aff) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 19 0x66dfc)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 1 13 0x1138) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 19 0x54694)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 17 0x11284) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 18 0x37335)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 17 0x15635) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (Digits.leaf [0, 1])
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 1 15 0x45e3) 6 19 20 (by decide) frob19 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 19 0x66f18) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x89c20) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 20 0xf553e) (Digits.leaf [1, 0, 1, 1]) (encoded 2 2 0x10001) (encoded 2 0 0x20) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 2 20 0xfaf54) (encoded 2 1 0xc579) (encoded 4 2 0x1212999565151101) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 2 18 0x3b276) (encodedSized 2 2 19 0x513fd) (encoded 2 1 0xe00f) (Digits.leaf [1]) (encoded 4 2 0xa6a695aaa5500) frob5 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 2 F 10 := by
  refine ⟨coprimeStep 2 10 F R10 (encodedSized 2 2 20 0xa641d) (encodedSized 2 2 20 0xe87aa) (encoded 2 2 0x71003) (encoded 2 2 0x40010001) (encoded 4 2 0x541669445954440) frob10 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 20 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 20 (by decide) (by decide) (by decide) R20 frob20 (by rfl)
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
end Factor157

namespace Factor158
def F : Digits := (encodedSized 2 2 21 0x17485d)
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
def R5 : Digits := (encodedSized 2 2 20 0xf02e0)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 13 0x1660) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 20 0xe9742)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 19 0x4b1da) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 18 0x36d5d)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 19 0x4a235) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 20 0xd89a9)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 1 15 0x4ed8) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 19 0x7fdf5)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 19 0x4edc4) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 20 0x93c8e)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 17 0x12d5b) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 20 0xed8ff)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 19 0x58e1f) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 20 0xbf956)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 19 0x4a357) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 20 0xe2213)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 19 0x5d363) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 20 0xa5882)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 19 0x4a7e3) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 20 0x8297e)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 19 0x5c0c2) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 1 16 0xf35c)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 19 0x59868) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 20 0xa8dfd)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 1 11 0x4b1) 5 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 20 0xa70fe)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 19 0x5c42b) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 20 0x9cd22)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 19 0x5c09e) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (Digits.leaf [0, 1])
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 19 0x58aae) 6 19 20 (by decide) frob19 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 19 0x69c1a) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x83020) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 20 0x91aff) (Digits.leaf [1, 1, 0, 1]) (encoded 2 2 0x2e4009) (encoded 2 1 0x2500) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 2 20 0xe300d) (encoded 2 1 0xc5ef) (encoded 4 3 0x1516aaeae66aaa951) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 2 20 0xf02e2) (encodedSized 2 2 20 0xb1421) (encoded 2 2 0x7fe77) (encoded 8 3 0x4a4914492944d369224a24a241) (Digits.leaf []) frob5 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 2 F 10 := by
  refine ⟨coprimeStep 2 10 F R10 (encodedSized 2 2 20 0x93c8c) (encodedSized 2 2 20 0xe6afa) (encoded 2 2 0x6dcd5) (encoded 4 3 0x514100002000101111) (encoded 2 2 0x42090000) frob10 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 20 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 20 (by decide) (by decide) (by decide) R20 frob20 (by rfl)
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
end Factor158

namespace Factor159
def F : Digits := (encodedSized 4 4 65 0x1a1904951148215506618426012024a19)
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
def R4 : Digits := (encodedSized 4 3 64 0x66069200416466aa802a052a2a089421)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 2 3 55 0x40000000000000)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (Digits.leaf []) R3 7 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 18 0x58528449a) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 3 64 0x94a286821941a222010084594295a981)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 3 64 0xa06a9a500a164aa2886a10592a610186)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 3 63 0x18469248a61a1091a048542a406a6606) R4 7 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 3 63 0x291a41a68aa5166296892406842401a9) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 3 64 0x58248204a550448aa692408a6989a480)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 3 64 0x8942a94286948a5942869aa654024090)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 3 63 0x1a12aa1569989569501642129a2a2525) R5 7 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 3 63 0x11a940585aa801506152514662251050) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 3 62 0xa0264a5168269200191aa92221a4021)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 3 64 0x859a495502a61219a92a905424455404)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 3 63 0x1055a1a1696224145186515041856928) R6 7 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 3 63 0x269659a21914116264aaa5955929469a) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 3 63 0x26880016490a0900a6485569541462a6)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 3 64 0x58922188869605888525924149859214)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 3 59 0x128a402050046965928096a58548a1) R7 7 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 3 61 0x2219644524a2422a485998591695265) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 3 64 0x40a18802058881668228584a5044a2aa)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 3 64 0xa5482a069a00454414048828884491a1)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 3 61 0x188aa8665a54054141448568a6548a4) R8 7 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 3 62 0x5568669466946aa892891910a994448) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 3 63 0x22116a811064584298a01a862099185a)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 3 63 0x150920a85526108506556228a4896954)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 3 63 0x162015a5269151a08545485908564449) R9 7 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 3 62 0x649a09a885aa289044128805a5a9145) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 3 64 0x4082515026926606685a0a8942819561)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 3 64 0x645964254a58a00241a61282a60864a8)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 3 61 0x1592505a6816816a4459020a9a60a85) R10 7 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 3 62 0x8162aa0156059425511451a48888052) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 3 63 0x19085458685a54481a69890a2a64a011)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 3 64 0x902a4159aa8a65a08096646261044a29)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 3 63 0x162a18a6424005956965894580644244) R11 7 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 3 63 0x2288946a6611906208a81550426184a8) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 3 64 0x69288151a6a56455992860aa4966500a)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 3 64 0x9594455122689889208a6860a9051a09)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 3 61 0x180050426411069a850110a98011584) R12 7 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 3 62 0x9906081451a284aa2214992a681415a) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 3 63 0x285a490505485506a454850969216882)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 3 64 0x5168a404882080812412849081a42855)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 3 63 0x1aa9a498a525aa6616a1028469589594) R13 7 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 3 63 0x14a0a926012842885128a28421a49024) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 3 64 0xa41988081422002881298558996a6944)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 3 64 0x955a24865994102800a9926566602264)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 3 61 0x1204848842260040064641522618841) R14 7 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 3 62 0x514241528202498912a965a06a492a4) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 3 64 0x821964a0a29582805a16a5966a9a8544)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 3 63 0x1a2a8960098214a6a225869406658902)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 3 63 0x10552496244065812456a60405464115) R15 7 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 3 62 0xa4aa269529866684642529a45604954) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 3 64 0xa0626224449401989a1946a8651a9560)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 3 64 0x51a50a055961a660526588aa442a8996)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 3 63 0x16815201a6200221a9a2a9002a900421) R16 7 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 3 63 0x248a4548684569021912508568a91158) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 3 63 0x1aa255910116422a560550a920998645)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 3 62 0x62a9995562659622805956a462a4589)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 3 63 0x129566525040015a1215462511800092) R17 7 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 3 61 0x2aa5658566608aa844280426a016856) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 3 62 0x9252a590944566952965066516960a9)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 3 63 0x209481181a4919429864a40482a411a2)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 3 61 0x1a455a5a48899a916256a6a45829016) R18 7 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 3 61 0x20145010890aa4a006286aa8a129205) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 3 63 0x29614560a061054621a0a1508880a981)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 3 63 0x29920268525164891244209081456a94)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 3 59 0x19989429008080261a1a2450164255) R19 7 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 3 60 0x5140944024418008a020a6a1a52492) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 3 61 0x28a1149a65a0442a6a8a52a62008a18)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 3 64 0x80412162a94560889592928208959a6a)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 3 61 0x10a1955044500148a499a90114026a2) R20 7 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 3 62 0x686826269a4964196859411a921625a) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 3 64 0xa2056a1509a88026564204a651658a11)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 3 63 0x220aa5144590a50220249914266a9499)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 3 57 0x12448a2120a9a02459a8448918a12) R21 7 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 3 59 0x1982650096110800949291841a0506) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 3 63 0x28900829889892a58151842889086016)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 3 64 0xa96269559924456216a142804242060a)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 3 63 0x12500186a05295409844156962258602) R22 7 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 3 63 0x106a48a90014659a5256a0416a292924) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 3 64 0x6a255060898015548aa51519a609224a)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 3 64 0x610142608912a118949a08a19a656954)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 3 61 0x126a00a8868a02982855a000a541155) R23 7 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 3 62 0xaa1494451948668aa11480089204a85) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 3 62 0x96aa1a849819096489884610a9a0221)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 3 61 0x110aa962096929516604aa965211982)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 3 63 0x1a6a91498422920655a4160506482646) R24 7 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 3 60 0x465654958918446609515946a10564) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 3 64 0x6a8989806549682091081a4564418962)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 3 64 0x860865a95a666566024010006089a205)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 3 59 0x1a9206655a1a19988014a814890948) R25 7 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 3 61 0x1290016412942812048206244949092) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 3 64 0xa60950251508854a4824a50445984480)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 3 62 0x4a924aaa554a1966a42815528156825)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 3 63 0x1a4541211494284699a5906594998168) R26 7 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 3 61 0x126a169586225469460862219a46aa6) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 3 64 0x5161915a19a415801a91198285860656)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 3 64 0x8498a04614618a060566814592645265)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 3 63 0x102601021028052518040a66102a4146) R27 7 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 3 63 0x192221905a506a4412a1821108589a91) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 3 62 0x892666a5048500012061a9801928225)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 3 64 0x64842598562a8985816526219224a620)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 3 63 0x1249918694aa2498a204122aa9460299) R28 7 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 3 63 0x16aa0494524a09a822a8556618056996) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 3 63 0x1a5840a1522a6912492a6496969a0555)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 3 62 0xa94068066601465246a814004904024)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 3 59 0x151485158640411262222565550219) R29 7 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 3 59 0x1a0414899952655994185160a8182a) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 3 64 0xa2a86285126581410818158a9555628a)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 3 61 0x26a601484540250995aa05680411811)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 3 61 0x1a982148a48a9602408498554989518) R30 7 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 3 59 0x266800aa461499956800600965a916) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 3 63 0x166a6a22824050016555499958816410)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 3 64 0x591658a901a890248a02496014414280)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 3 63 0x1242409955266546999a68806a840001) R31 7 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 3 63 0x225929a1464a65409a52a2a5a9841020) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 3 63 0x190a2a954a429669a528952a4192060a)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 3 64 0x6524211910481626aa60499986a18aa2)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 3 61 0x100604406a102594898a06994a41855) R32 7 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 3 62 0x544202881008a6841025a8559a51649) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 3 62 0x94a0114418699025511941896199680)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 3 64 0x9189150506091146a0a609409508089a)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 3 61 0x1801a162928525260981660920a008a) R33 7 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 3 62 0x954009846a602820414652104a89221) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 3 64 0x692405814986105198442a8a501920aa)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 3 64 0x4628a5244869865286112416a4241524)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 3 59 0x1a1201a5a5648156a1a0a26119a048) R34 7 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 3 61 0x22485989a65a5480128a28059a80669) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (encodedSized 4 3 64 0x6844944892299146125044a012296820)
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 3 64 0x42594106048458449418699a088a1842)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 3 63 0x1aaa9a8686aa202a6a9026a915215166) R35 7 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 3 63 0x101a1146646805a6214a106951514549) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
def R37 : Digits := (encodedSized 4 3 63 0x1625408a416a805850848448519a4988)
theorem u37 : PowerClaim 3 F R36 1 R36 := powOneStep 3 _ _
def r37_2 : Digits := (encodedSized 4 3 64 0xa9442964942a51a01299a81262025944)
theorem p37_2 : PowerClaim 3 F R36 2 r37_2 := by
  exact mulStep 3 F R36 R36 r37_2 (encodedSized 4 3 63 0x1a151482a15a022561988992901594a8) R36 7 1 1 2 (by decide) u37 u37 (by decide)
theorem p37_3 : PowerClaim 3 F R36 3 R37 := by
  exact mulStep 3 F r37_2 R36 R37 (encodedSized 4 3 63 0x2a5aa05845505a16029104a6a5559914) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
theorem frob37 : FrobClaim 3 F 37 R37 :=
  powerStepAt 3 F R36 R37 36 37 (by decide) frob36 p37_3
def R38 : Digits := (encodedSized 4 3 64 0x565a952016618a688a06a4a0988a2065)
theorem u38 : PowerClaim 3 F R37 1 R37 := powOneStep 3 _ _
def r38_2 : Digits := (encodedSized 4 3 64 0x60426664581a5869648295910a682196)
theorem p38_2 : PowerClaim 3 F R37 2 r38_2 := by
  exact mulStep 3 F R37 R37 r38_2 (encodedSized 4 3 61 0x106649988556684a41694aa6296a821) R37 7 1 1 2 (by decide) u38 u38 (by decide)
theorem p38_3 : PowerClaim 3 F R37 3 R38 := by
  exact mulStep 3 F r38_2 R37 R38 (encodedSized 4 3 62 0x524248a6a59a45204628aa2280a690a) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
theorem frob38 : FrobClaim 3 F 38 R38 :=
  powerStepAt 3 F R37 R38 37 38 (by decide) frob37 p38_3
def R39 : Digits := (encodedSized 4 3 60 0x8121aa488048429122698105082585)
theorem u39 : PowerClaim 3 F R38 1 R38 := powOneStep 3 _ _
def r39_2 : Digits := (encodedSized 4 3 64 0x521969468a9149004640528100909862)
theorem p39_2 : PowerClaim 3 F R38 2 r39_2 := by
  exact mulStep 3 F R38 R38 r39_2 (encodedSized 4 3 63 0x1160a0a91055146a5524145021590826) R38 7 1 1 2 (by decide) u39 u39 (by decide)
theorem p39_3 : PowerClaim 3 F R38 3 R39 := by
  exact mulStep 3 F r39_2 R38 R39 (encodedSized 4 3 63 0x108a120251104161a611094142540099) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
theorem frob39 : FrobClaim 3 F 39 R39 :=
  powerStepAt 3 F R38 R39 38 39 (by decide) frob38 p39_3
def R40 : Digits := (encodedSized 4 3 64 0x886269a620541a821085955a46651a55)
theorem u40 : PowerClaim 3 F R39 1 R39 := powOneStep 3 _ _
def r40_2 : Digits := (encodedSized 4 3 63 0x22602014019268588951a929aa45196a)
theorem p40_2 : PowerClaim 3 F R39 2 r40_2 := by
  exact mulStep 3 F R39 R39 r40_2 (encodedSized 4 3 55 0x1668015141512609222696845a2a) R39 7 1 1 2 (by decide) u40 u40 (by decide)
theorem p40_3 : PowerClaim 3 F R39 3 R40 := by
  exact mulStep 3 F r40_2 R39 R40 (encodedSized 4 3 58 0x5295028645a829699485610621085) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
theorem frob40 : FrobClaim 3 F 40 R40 :=
  powerStepAt 3 F R39 R40 39 40 (by decide) frob39 p40_3
def R41 : Digits := (encodedSized 4 3 64 0x8889a58551a5282a9969252466a26089)
theorem u41 : PowerClaim 3 F R40 1 R40 := powOneStep 3 _ _
def r41_2 : Digits := (encodedSized 4 3 64 0x5a4a865458a1216486a6984a56996644)
theorem p41_2 : PowerClaim 3 F R40 2 r41_2 := by
  exact mulStep 3 F R40 R40 r41_2 (encodedSized 4 3 63 0x159848165012955554246949a1655999) R40 7 1 1 2 (by decide) u41 u41 (by decide)
theorem p41_3 : PowerClaim 3 F R40 3 R41 := by
  exact mulStep 3 F r41_2 R40 R41 (encodedSized 4 3 63 0x244049690066462908a0a4a848596286) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
theorem frob41 : FrobClaim 3 F 41 R41 :=
  powerStepAt 3 F R40 R41 40 41 (by decide) frob40 p41_3
def R42 : Digits := (encodedSized 4 3 62 0x859914a949026a1085660a2aaa65154)
theorem u42 : PowerClaim 3 F R41 1 R41 := powOneStep 3 _ _
def r42_2 : Digits := (encodedSized 4 3 64 0x555a21254888250a5251428400619211)
theorem p42_2 : PowerClaim 3 F R41 2 r42_2 := by
  exact mulStep 3 F R41 R41 r42_2 (encodedSized 4 3 63 0x15a418a42480184565a25a01a64a4054) R41 7 1 1 2 (by decide) u42 u42 (by decide)
theorem p42_3 : PowerClaim 3 F R41 3 R42 := by
  exact mulStep 3 F r42_2 R41 R42 (encodedSized 4 3 63 0x252109000a14592a851600a9880a0499) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
theorem frob42 : FrobClaim 3 F 42 R42 :=
  powerStepAt 3 F R41 R42 41 42 (by decide) frob41 p42_3
def R43 : Digits := (encodedSized 4 3 64 0x415a402699a28186468999a864a804aa)
theorem u43 : PowerClaim 3 F R42 1 R42 := powOneStep 3 _ _
def r43_2 : Digits := (encodedSized 4 3 64 0xa9166026aa6258855a8522a628129900)
theorem p43_2 : PowerClaim 3 F R42 2 r43_2 := by
  exact mulStep 3 F R42 R42 r43_2 (encodedSized 4 3 59 0x14921529981954298295604085a110) R42 7 1 1 2 (by decide) u43 u43 (by decide)
theorem p43_3 : PowerClaim 3 F R42 3 R43 := by
  exact mulStep 3 F r43_2 R42 R43 (encodedSized 4 3 61 0x188259440954a8599595a4915954869) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
theorem frob43 : FrobClaim 3 F 43 R43 :=
  powerStepAt 3 F R42 R43 42 43 (by decide) frob42 p43_3
def R44 : Digits := (encodedSized 4 3 64 0xa98a8901461a8a6694248a681a985144)
theorem u44 : PowerClaim 3 F R43 1 R43 := powOneStep 3 _ _
def r44_2 : Digits := (encodedSized 4 3 64 0xa84a485a548292601552890aa2a259a6)
theorem p44_2 : PowerClaim 3 F R43 2 r44_2 := by
  exact mulStep 3 F R43 R43 r44_2 (encodedSized 4 3 63 0x16a241999a548269200a11aa88096862) R43 7 1 1 2 (by decide) u44 u44 (by decide)
theorem p44_3 : PowerClaim 3 F R43 3 R44 := by
  exact mulStep 3 F r44_2 R43 R44 (encodedSized 4 3 63 0x2694408209224020205586a6a6625941) R43 7 2 1 3 (by decide) p44_2 u44 (by decide)
theorem frob44 : FrobClaim 3 F 44 R44 :=
  powerStepAt 3 F R43 R44 43 44 (by decide) frob43 p44_3
def R45 : Digits := (encodedSized 4 3 62 0x885052986618a85a2a05048518a5a02)
theorem u45 : PowerClaim 3 F R44 1 R44 := powOneStep 3 _ _
def r45_2 : Digits := (encodedSized 4 3 63 0x11aa064622918215551556aa21895025)
theorem p45_2 : PowerClaim 3 F R44 2 r45_2 := by
  exact mulStep 3 F R44 R44 r45_2 (encodedSized 4 3 63 0x116422654025508695886a8588545816) R44 7 1 1 2 (by decide) u45 u45 (by decide)
theorem p45_3 : PowerClaim 3 F R44 3 R45 := by
  exact mulStep 3 F r45_2 R44 R45 (encodedSized 4 3 62 0x949419465aa0a444488510886885229) R44 7 2 1 3 (by decide) p45_2 u45 (by decide)
theorem frob45 : FrobClaim 3 F 45 R45 :=
  powerStepAt 3 F R44 R45 44 45 (by decide) frob44 p45_3
def R46 : Digits := (encodedSized 4 3 64 0x6584511461aa5a191a1129684011a950)
theorem u46 : PowerClaim 3 F R45 1 R45 := powOneStep 3 _ _
def r46_2 : Digits := (encodedSized 4 3 64 0x986646602622490a998904566828621a)
theorem p46_2 : PowerClaim 3 F R45 2 r46_2 := by
  exact mulStep 3 F R45 R45 r46_2 (encodedSized 4 3 59 0x159689a8982264a4649118894a4202) R45 7 1 1 2 (by decide) u46 u46 (by decide)
theorem p46_3 : PowerClaim 3 F R45 3 R46 := by
  exact mulStep 3 F r46_2 R45 R46 (encodedSized 4 3 61 0x1085605459525a20402a842685902a9) R45 7 2 1 3 (by decide) p46_2 u46 (by decide)
theorem frob46 : FrobClaim 3 F 46 R46 :=
  powerStepAt 3 F R45 R46 45 46 (by decide) frob45 p46_3
def R47 : Digits := (encodedSized 4 3 64 0xa40aa898289952690851808555210680)
theorem u47 : PowerClaim 3 F R46 1 R46 := powOneStep 3 _ _
def r47_2 : Digits := (encodedSized 4 3 64 0xa8a04102048a058502222598594a205a)
theorem p47_2 : PowerClaim 3 F R46 2 r47_2 := by
  exact mulStep 3 F R46 R46 r47_2 (encodedSized 4 3 63 0x18905924211205508020646554202609) R46 7 1 1 2 (by decide) u47 u47 (by decide)
theorem p47_3 : PowerClaim 3 F R46 3 R47 := by
  exact mulStep 3 F r47_2 R46 R47 (encodedSized 4 3 63 0x284589a8a99a4610218416910a220a60) R46 7 2 1 3 (by decide) p47_2 u47 (by decide)
theorem frob47 : FrobClaim 3 F 47 R47 :=
  powerStepAt 3 F R46 R47 46 47 (by decide) frob46 p47_3
def R48 : Digits := (encodedSized 4 3 64 0x951151a1866656206a91a4a1a44a4156)
theorem u48 : PowerClaim 3 F R47 1 R47 := powOneStep 3 _ _
def r48_2 : Digits := (encodedSized 4 3 64 0x9424a0a9aa240144a90421221104a146)
theorem p48_2 : PowerClaim 3 F R47 2 r48_2 := by
  exact mulStep 3 F R47 R47 r48_2 (encodedSized 4 3 63 0x1052821a0a6a482248940005a8445a61) R47 7 1 1 2 (by decide) u48 u48 (by decide)
theorem p48_3 : PowerClaim 3 F R47 3 R48 := by
  exact mulStep 3 F r48_2 R47 R48 (encodedSized 4 3 63 0x162112105422691409a2aaa20aa6a451) R47 7 2 1 3 (by decide) p48_2 u48 (by decide)
theorem frob48 : FrobClaim 3 F 48 R48 :=
  powerStepAt 3 F R47 R48 47 48 (by decide) frob47 p48_3
def R49 : Digits := (encodedSized 4 3 64 0x502229650494992919140a2654219105)
theorem u49 : PowerClaim 3 F R48 1 R48 := powOneStep 3 _ _
def r49_2 : Digits := (encodedSized 4 3 64 0xa68609908268056065a62a18a9056082)
theorem p49_2 : PowerClaim 3 F R48 2 r49_2 := by
  exact mulStep 3 F R48 R48 r49_2 (encodedSized 4 3 63 0x1a6844a1086119121109000950144142) R48 7 1 1 2 (by decide) u49 u49 (by decide)
theorem p49_3 : PowerClaim 3 F R48 3 R49 := by
  exact mulStep 3 F r49_2 R48 R49 (encodedSized 4 3 63 0x16185542a8a4901a4948a95841691284) R48 7 2 1 3 (by decide) p49_2 u49 (by decide)
theorem frob49 : FrobClaim 3 F 49 R49 :=
  powerStepAt 3 F R48 R49 48 49 (by decide) frob48 p49_3
def R50 : Digits := (encodedSized 4 3 64 0x90a266510a621426045aa96800a99512)
theorem u50 : PowerClaim 3 F R49 1 R49 := powOneStep 3 _ _
def r50_2 : Digits := (encodedSized 4 3 63 0x126281146815a6849894940105400864)
theorem p50_2 : PowerClaim 3 F R49 2 r50_2 := by
  exact mulStep 3 F R49 R49 r50_2 (encodedSized 4 3 63 0x12865a0a55859609a542222969621009) R49 7 1 1 2 (by decide) u50 u50 (by decide)
theorem p50_3 : PowerClaim 3 F R49 3 R50 := by
  exact mulStep 3 F r50_2 R49 R50 (encodedSized 4 3 62 0x698065606224285a846062128a20249) R49 7 2 1 3 (by decide) p50_2 u50 (by decide)
theorem frob50 : FrobClaim 3 F 50 R50 :=
  powerStepAt 3 F R49 R50 49 50 (by decide) frob49 p50_3
def R51 : Digits := (encodedSized 4 3 61 0x169a1242689aa2a9a61a68094880464)
theorem u51 : PowerClaim 3 F R50 1 R50 := powOneStep 3 _ _
def r51_2 : Digits := (encodedSized 4 3 64 0xa62aa5966502224419619252a096820a)
theorem p51_2 : PowerClaim 3 F R50 2 r51_2 := by
  exact mulStep 3 F R50 R50 r51_2 (encodedSized 4 3 63 0x192515982614a10816851104208042a2) R50 7 1 1 2 (by decide) u51 u51 (by decide)
theorem p51_3 : PowerClaim 3 F R50 3 R51 := by
  exact mulStep 3 F r51_2 R50 R51 (encodedSized 4 3 63 0x14290a4199a6600204a9225016a50105) R50 7 2 1 3 (by decide) p51_2 u51 (by decide)
theorem frob51 : FrobClaim 3 F 51 R51 :=
  powerStepAt 3 F R50 R51 50 51 (by decide) frob50 p51_3
def R52 : Digits := (encodedSized 4 3 64 0x694918611582911a181a162a08248a48)
theorem u52 : PowerClaim 3 F R51 1 R51 := powOneStep 3 _ _
def r52_2 : Digits := (encodedSized 4 3 63 0x299a14422a8856594042a12216565699)
theorem p52_2 : PowerClaim 3 F R51 2 r52_2 := by
  exact mulStep 3 F R51 R51 r52_2 (encodedSized 4 3 57 0x10a41621250690a20410a24422612) R51 7 1 1 2 (by decide) u52 u52 (by decide)
theorem p52_3 : PowerClaim 3 F R51 3 R52 := by
  exact mulStep 3 F r52_2 R51 R52 (encodedSized 4 3 59 0x20a112a4590485a2a9685555509108) R51 7 2 1 3 (by decide) p52_2 u52 (by decide)
theorem frob52 : FrobClaim 3 F 52 R52 :=
  powerStepAt 3 F R51 R52 51 52 (by decide) frob51 p52_3
def R53 : Digits := (encodedSized 4 3 62 0x9a21581a465459049a0845a196a6611)
theorem u53 : PowerClaim 3 F R52 1 R52 := powOneStep 3 _ _
def r53_2 : Digits := (encodedSized 4 3 63 0x11a5189aa2a81a5a61461a46249a889a)
theorem p53_2 : PowerClaim 3 F R52 2 r53_2 := by
  exact mulStep 3 F R52 R52 r53_2 (encodedSized 4 3 63 0x1a951aa419a0110599a55a8620084519) R52 7 1 1 2 (by decide) u53 u53 (by decide)
theorem p53_3 : PowerClaim 3 F R52 3 R53 := by
  exact mulStep 3 F r53_2 R52 R53 (encodedSized 4 3 62 0x442054195900a900952508511085692) R52 7 2 1 3 (by decide) p53_2 u53 (by decide)
theorem frob53 : FrobClaim 3 F 53 R53 :=
  powerStepAt 3 F R52 R53 52 53 (by decide) frob52 p53_3
def R54 : Digits := (encodedSized 4 3 64 0xa2805805061402205026a2549a2525a0)
theorem u54 : PowerClaim 3 F R53 1 R53 := powOneStep 3 _ _
def r54_2 : Digits := (encodedSized 4 3 64 0x48402009920540649258851a490a1916)
theorem p54_2 : PowerClaim 3 F R53 2 r54_2 := by
  exact mulStep 3 F R53 R53 r54_2 (encodedSized 4 3 59 0x188a0941495951a05a28a5a2994286) R53 7 1 1 2 (by decide) u54 u54 (by decide)
theorem p54_3 : PowerClaim 3 F R53 3 R54 := by
  exact mulStep 3 F r54_2 R53 R54 (encodedSized 4 3 61 0x220150549496891041411a126458062) R53 7 2 1 3 (by decide) p54_2 u54 (by decide)
theorem frob54 : FrobClaim 3 F 54 R54 :=
  powerStepAt 3 F R53 R54 53 54 (by decide) frob53 p54_3
def R55 : Digits := (encodedSized 4 3 63 0x16002259269451508221441aa0229a25)
theorem u55 : PowerClaim 3 F R54 1 R54 := powOneStep 3 _ _
def r55_2 : Digits := (encodedSized 4 3 64 0x4449025514999441556a128445226856)
theorem p55_2 : PowerClaim 3 F R54 2 r55_2 := by
  exact mulStep 3 F R54 R54 r55_2 (encodedSized 4 3 63 0x12460925522429200549118418a86911) R54 7 1 1 2 (by decide) u55 u55 (by decide)
theorem p55_3 : PowerClaim 3 F R54 3 R55 := by
  exact mulStep 3 F r55_2 R54 R55 (encodedSized 4 3 63 0x2669a0550404080916a2054862142616) R54 7 2 1 3 (by decide) p55_2 u55 (by decide)
theorem frob55 : FrobClaim 3 F 55 R55 :=
  powerStepAt 3 F R54 R55 54 55 (by decide) frob54 p55_3
def R56 : Digits := (encodedSized 4 3 64 0xa2506614194811aa146a18a521a59a5a)
theorem u56 : PowerClaim 3 F R55 1 R55 := powOneStep 3 _ _
def r56_2 : Digits := (encodedSized 4 3 64 0x4925aa0a181a445a0904610991942186)
theorem p56_2 : PowerClaim 3 F R55 2 r56_2 := by
  exact mulStep 3 F R55 R55 r56_2 (encodedSized 4 3 61 0x1050898211942081820542010422682) R55 7 1 1 2 (by decide) u56 u56 (by decide)
theorem p56_3 : PowerClaim 3 F R55 3 R56 := by
  exact mulStep 3 F r56_2 R55 R56 (encodedSized 4 3 62 0x64a6688169919898a5404250aa41564) R55 7 2 1 3 (by decide) p56_2 u56 (by decide)
theorem frob56 : FrobClaim 3 F 56 R56 :=
  powerStepAt 3 F R55 R56 55 56 (by decide) frob55 p56_3
def R57 : Digits := (encodedSized 4 3 64 0x5a845059219411868a19469294224855)
theorem u57 : PowerClaim 3 F R56 1 R56 := powOneStep 3 _ _
def r57_2 : Digits := (encodedSized 4 3 61 0x1a4195a91846444a199952240616aa1)
theorem p57_2 : PowerClaim 3 F R56 2 r57_2 := by
  exact mulStep 3 F R56 R56 r57_2 (encodedSized 4 3 63 0x12611210585248654681a90842855028) R56 7 1 1 2 (by decide) u57 u57 (by decide)
theorem p57_3 : PowerClaim 3 F R56 3 R57 := by
  exact mulStep 3 F r57_2 R56 R57 (encodedSized 4 3 60 0xa12445866809699462a016544819a9) R56 7 2 1 3 (by decide) p57_2 u57 (by decide)
theorem frob57 : FrobClaim 3 F 57 R57 :=
  powerStepAt 3 F R56 R57 56 57 (by decide) frob56 p57_3
def R58 : Digits := (encodedSized 4 3 64 0x4860994620241019a44aa1a9208810a0)
theorem u58 : PowerClaim 3 F R57 1 R57 := powOneStep 3 _ _
def r58_2 : Digits := (encodedSized 4 3 64 0xa01891a5180191aa695106104a241460)
theorem p58_2 : PowerClaim 3 F R57 2 r58_2 := by
  exact mulStep 3 F R57 R57 r58_2 (encodedSized 4 3 63 0x1094256552a46492464460a246919501) R57 7 1 1 2 (by decide) u58 u58 (by decide)
theorem p58_3 : PowerClaim 3 F R57 3 R58 := by
  exact mulStep 3 F r58_2 R57 R58 (encodedSized 4 3 63 0x224808842a55126a8a4122111528a540) R57 7 2 1 3 (by decide) p58_2 u58 (by decide)
theorem frob58 : FrobClaim 3 F 58 R58 :=
  powerStepAt 3 F R57 R58 57 58 (by decide) frob57 p58_3
def R59 : Digits := (encodedSized 4 3 64 0x54015269960026482051a26884594112)
theorem u59 : PowerClaim 3 F R58 1 R58 := powOneStep 3 _ _
def r59_2 : Digits := (encodedSized 4 3 64 0x51a219655a695152424a8249a5a0659a)
theorem p59_2 : PowerClaim 3 F R58 2 r59_2 := by
  exact mulStep 3 F R58 R58 r59_2 (encodedSized 4 3 63 0x1448a1445a9616888096a06201644889) R58 7 1 1 2 (by decide) u59 u59 (by decide)
theorem p59_3 : PowerClaim 3 F R58 3 R59 := by
  exact mulStep 3 F r59_2 R58 R59 (encodedSized 4 3 63 0x1a616a64891861558468825a21825945) R58 7 2 1 3 (by decide) p59_2 u59 (by decide)
theorem frob59 : FrobClaim 3 F 59 R59 :=
  powerStepAt 3 F R58 R59 58 59 (by decide) frob58 p59_3
def R60 : Digits := (encodedSized 4 3 62 0x50a40659966408925546100a499a580)
theorem u60 : PowerClaim 3 F R59 1 R59 := powOneStep 3 _ _
def r60_2 : Digits := (encodedSized 4 3 63 0x1029a15818254688909802522521a015)
theorem p60_2 : PowerClaim 3 F R59 2 r60_2 := by
  exact mulStep 3 F R59 R59 r60_2 (encodedSized 4 3 63 0x111906a209456606116aaa640a498828) R59 7 1 1 2 (by decide) u60 u60 (by decide)
theorem p60_3 : PowerClaim 3 F R59 3 R60 := by
  exact mulStep 3 F r60_2 R59 R60 (encodedSized 4 3 62 0x64a14a500842186260268a559108526) R59 7 2 1 3 (by decide) p60_2 u60 (by decide)
theorem frob60 : FrobClaim 3 F 60 R60 :=
  powerStepAt 3 F R59 R60 59 60 (by decide) frob59 p60_3
def R61 : Digits := (encodedSized 4 3 64 0x66519206120082208145516559862262)
theorem u61 : PowerClaim 3 F R60 1 R60 := powOneStep 3 _ _
def r61_2 : Digits := (encodedSized 4 3 64 0x98518522515409496068860a51814a11)
theorem p61_2 : PowerClaim 3 F R60 2 r61_2 := by
  exact mulStep 3 F R60 R60 r61_2 (encodedSized 4 3 59 0x1291150412928984684a181162512a) R60 7 1 1 2 (by decide) u61 u61 (by decide)
theorem p61_3 : PowerClaim 3 F R60 3 R61 := by
  exact mulStep 3 F r61_2 R60 R61 (encodedSized 4 3 61 0x298449102a81466610a649920809455) R60 7 2 1 3 (by decide) p61_2 u61 (by decide)
theorem frob61 : FrobClaim 3 F 61 R61 :=
  powerStepAt 3 F R60 R61 60 61 (by decide) frob60 p61_3
def R62 : Digits := (encodedSized 4 3 64 0x6914481969285841a8a4580a605a4998)
theorem u62 : PowerClaim 3 F R61 1 R61 := powOneStep 3 _ _
def r62_2 : Digits := (encodedSized 4 3 64 0x5101605628919a128002852506501260)
theorem p62_2 : PowerClaim 3 F R61 2 r62_2 := by
  exact mulStep 3 F R61 R61 r62_2 (encodedSized 4 3 63 0x1861101400296a62142994594a8a0985) R61 7 1 1 2 (by decide) u62 u62 (by decide)
theorem p62_3 : PowerClaim 3 F R61 3 R62 := by
  exact mulStep 3 F r62_2 R61 R62 (encodedSized 4 3 63 0x16590958284a64562165102514469014) R61 7 2 1 3 (by decide) p62_2 u62 (by decide)
theorem frob62 : FrobClaim 3 F 62 R62 :=
  powerStepAt 3 F R61 R62 61 62 (by decide) frob61 p62_3
def R63 : Digits := (encodedSized 4 3 64 0x645181a095464422969998a0a4a46458)
theorem u63 : PowerClaim 3 F R62 1 R62 := powOneStep 3 _ _
def r63_2 : Digits := (encodedSized 4 3 64 0x85211504a81a16a1a5801408692484a0)
theorem p63_2 : PowerClaim 3 F R62 2 r63_2 := by
  exact mulStep 3 F R62 R62 r63_2 (encodedSized 4 3 63 0x1aa2986895584a115820a59a50629a60) R62 7 1 1 2 (by decide) u63 u63 (by decide)
theorem p63_3 : PowerClaim 3 F R62 3 R63 := by
  exact mulStep 3 F r63_2 R62 R63 (encodedSized 4 3 63 0x2101998810662a969a4a645049406284) R62 7 2 1 3 (by decide) p63_2 u63 (by decide)
theorem frob63 : FrobClaim 3 F 63 R63 :=
  powerStepAt 3 F R62 R63 62 63 (by decide) frob62 p63_3
def R64 : Digits := (Digits.leaf [0, 1])
theorem u64 : PowerClaim 3 F R63 1 R63 := powOneStep 3 _ _
def r64_2 : Digits := (encodedSized 4 3 64 0x540459281691416808198811415529aa)
theorem p64_2 : PowerClaim 3 F R63 2 r64_2 := by
  exact mulStep 3 F R63 R63 r64_2 (encodedSized 4 3 63 0x18254642a9906a491114095641062a09) R63 7 1 1 2 (by decide) u64 u64 (by decide)
theorem p64_3 : PowerClaim 3 F R63 3 R64 := by
  exact mulStep 3 F r64_2 R63 R64 (encodedSized 4 3 63 0x1469960891251a9a9600195085199580) R63 7 2 1 3 (by decide) p64_2 u64 (by decide)
theorem frob64 : FrobClaim 3 F 64 R64 :=
  powerStepAt 3 F R63 R64 63 64 (by decide) frob63 p64_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 3 64 0x9a81884a251265a1818954a59559049a) (Digits.leaf [2, 0, 2]) (encoded 4 4 0x400408801041100006044010010018401) (encoded 4 3 0x21008400840400011004544400000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 3 64 0x602688125101a168406249aa0960244a) (encoded 4 1 0x115a2) (encoded 8 4 0x4a4da4da28165a4820d168a2d209a8d308964a04224a2d469b401) (encoded 2 2 0x80000) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 3 F 4 := by
  refine ⟨coprimeStep 3 4 F R4 (encodedSized 4 3 64 0x66069200416466aa802a052a2a089429) (encodedSized 4 3 64 0x9692452621990a81220a86088844aa4a) (encoded 4 3 0x26064665551a06101856412489246025) (encoded 4 4 0x100001409400100000000000000000000000000000000000000000000000000) (encoded 16 4 0x11100222000000000101022005734534420222585234747565774167c7327db695996241767855475a75c6c5446443503545454234442043002222200110) frob4 (by decide) (by decide)⟩
theorem coprime8 : FrobCoprime 3 F 8 := by
  refine ⟨coprimeStep 3 8 F R8 (encodedSized 4 3 63 0x26880016490a0900a6485569541462a2) (encodedSized 4 3 64 0x568049824a0210659849269285a49492) (encoded 4 3 0xa25065191616a4655a4022228a50a80) (encoded 8 4 0x12010024886080c8459552a802c994860104001a001280000084040000008000400000000000000000000001000000) (encoded 16 4 0x110000000000002200000000000002100000002013020002200034000201314602030354533810113140263623252535475242541120130012022002201) frob8 (by decide) (by decide)⟩
theorem coprime16 : FrobCoprime 3 F 16 := by
  refine ⟨coprimeStep 3 16 F R16 (encodedSized 4 3 64 0x821964a0a29582805a16a5966a9a8540) (encodedSized 4 3 64 0x52956545405408456659410516814525) (encoded 4 3 0x246652608a022a8a0095a4184621608a) (encoded 8 4 0xa0190402000002000012134010c0290001000400000000800000002000000000000000000040000000000203452291) (encoded 16 4 0x1000001100111100032110200000021010120002530053530545c04683230030401225003234420414115114234302012023313220141000001000000000) frob16 (by decide) (by decide)⟩
theorem coprime32 : FrobCoprime 3 F 32 := by
  refine ⟨coprimeStep 3 32 F R32 (encodedSized 4 3 63 0x166a6a22824050016555499958816418) (encodedSized 4 3 64 0x69010415294990589901a89988561419) (encoded 4 3 0x5a0246942a6119218411950a956a056) (encoded 8 4 0x1340020108000028000000200000000300000000000060004000180000801000004000204069248b212009) (encoded 8 4 0x144164004100800b24001b8512484a041ea98a2a81169121b0492004900422426c315a205448008000000000000) frob32 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 64 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 64 (by decide) (by decide) (by decide) R64 frob64 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 32 at hle
  change d ∣ 64 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he8 : d = 8
  · subst d; exact coprime8
  by_cases he16 : d = 16
  · subst d; exact coprime16
  by_cases he32 : d = 32
  · subst d; exact coprime32
  interval_cases d <;> norm_num at *
end Factor159
