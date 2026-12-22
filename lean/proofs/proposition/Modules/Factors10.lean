import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor28
def F : Digits := (encodedSized 2 3 40 0x8b008b808b)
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
def R6 : Digits := (encodedSized 2 3 35 0x702290110)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 26 0x22e0670) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 39 0x7e28101100)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 30 0x28767000) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 32 0xce416e80)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 38 0x28d7a96180) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 33 0x1e4000000)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 24 0xa9c000) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 39 0x51ffae5506)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 26 0x28ffd72) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 39 0x7133427702)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 38 0x20ccec2202) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 38 0x2d3f122f12)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 38 0x28745c2a02) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 36 0xd0cf20cf2)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 36 0x8135c08a2) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 38 0x28aad2d5df)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 32 0xab4f54b1) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 39 0x40ee8fdddc)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 36 0x8331be62f) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 39 0x774d3e3554)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 38 0x22e0c6785c) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 34 0x27be1ab15)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 38 0x285e2c834b) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 39 0x6e63614473)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 28 0x890ee0e) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 37 0x1dd4f569cf)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 38 0x2af98d70d6) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 38 0x2c72bd9688)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 34 0x285e2e0c3) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 38 0x3a2a3b9883)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 36 0x811504579) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 37 0x174caf4b81)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 36 0xa152e0edc) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 38 0x3876899714)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 34 0x20652413b) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 39 0x4432c5dadf)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 36 0xa1db6709d) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 39 0x748c866563)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 38 0x22c28df9e2) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 39 0x50949bbe0c)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 38 0x285413ffaf) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 36 0xa0ce7e76b)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 38 0x20cee8fd11) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 39 0x44d79d81d8)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 2 32 0x83392c03) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 33 0x170202002)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 38 0x22c22c00ee) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 34 0x339011004)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 2 26 0x2067000) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 36 0xe04440010)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 2 28 0xa9c0000) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 39 0x67a0cfc18b)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 2 32 0xa1d9c001) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 2 32 0xeca1ec40)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 38 0x2a708b814b) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 33 0x1a8000000)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 2 24 0xa17000) 6 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 38 0x2adb47453c)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 2 26 0x2adb474) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 3 39 0x41dc5c5980)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 36 0x83b8b8b30) 7 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 2 29 0x11717160)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 38 0x22e2e2e020) 7 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 33 0x116000000)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 2 18 0x22c00) 6 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (Digits.leaf [0, 1])
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 2 26 0x22c022e) 7 38 39 (by decide) frob38 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 38 0x3c803cbfc3) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x7000707f04) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 32 0x8a14a2c5) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x14204500) frob3 (by decide) (by decide)⟩
theorem coprime13 : FrobCoprime 2 F 13 := by
  refine ⟨coprimeStep 2 13 F R13 (encodedSized 2 3 36 0xd0cf20cf0) (encodedSized 2 3 36 0xe0360745c) (encoded 2 2 0x87dd01d7) (encoded 4 4 0x140100000004440000004944000004555) (encoded 4 4 0x540010200015b0011016a00000015100000) frob13 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 39 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 39 (by decide) (by decide) (by decide) R39 frob39 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 19 at hle
  change d ∣ 39 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he13 : d = 13
  · subst d; exact coprime13
  interval_cases d <;> norm_num at *
end Factor28

namespace Factor29
def F : Digits := (encodedSized 2 2 28 0xd400545)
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
def R5 : Digits := (encodedSized 2 2 25 0x1c0d917)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (Digits.leaf [1, 1, 0, 1, 1, 1]) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 27 0x7690e74)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 22 0x3650f5) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 27 0x61ed928)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 26 0x3665f58) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 24 0xb73e78)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 26 0x35e1158) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 27 0x4c0ec21)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 20 0xe1ef5) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 25 0x16ac6ff)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 26 0x3bffee6) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 26 0x28a1152)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 22 0x38786b) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 26 0x380a0ae)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 24 0xe265a2) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 27 0x7e0aa4d)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 24 0xd943ed) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 26 0x3dd4c97)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 26 0x3689bbe) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 27 0x6cb606c)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 24 0xdac70d) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 26 0x2de9298)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 26 0x3535168) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 23 0x488c30)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 24 0xe1efb0) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 27 0x77f12ca)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 18 0x3bc42) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 27 0x419f652)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 26 0x366672e) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 2 27 0x4bda424)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 26 0x3b2b3a0) 6 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 2 27 0x7f76f5d)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 2 26 0x3bc96a9) 6 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 2 26 0x31bc4d7)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 26 0x368a3fe) 6 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 27 0x5b9e45f)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 2 24 0xd7bcc2) 6 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 2 27 0x5ee8516)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 26 0x387bd7f) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 2 27 0x6a16ebf)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 2 26 0x38437b7) 6 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 2 25 0x100d6d8)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 26 0x3500169) 6 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (Digits.leaf [0, 1])
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 2 22 0x3b286a) 6 26 27 (by decide) frob26 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 26 0x260019e) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x800238) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 26 0x2df7f1d) (encoded 2 0 0x67) (encoded 2 3 0x1380001c5) (encoded 2 2 0x3e0000) frob3 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 2 27 0x4c0ec23) (encodedSized 2 2 25 0x1dfc4b2) (encoded 2 2 0xb558bb) (encoded 4 3 0x400000000010100008444041) (encoded 4 3 0x1004495a2545459580000000) frob9 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 27 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 27 (by decide) (by decide) (by decide) R27 frob27 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 13 at hle
  change d ∣ 27 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he9 : d = 9
  · subst d; exact coprime9
  interval_cases d <;> norm_num at *
end Factor29

namespace Factor30
def F : Digits := (encodedSized 4 2 17 0x1550a0265)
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
def R3 : Digits := (encodedSized 4 1 15 0x164a9a99)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 4 1 14 0x4481644)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf [0, 2, 1]) R2 5 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf [2, 2, 2, 2, 1, 2, 1]) R2 5 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 1 16 0xa92a2604)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 1 16 0x84080129)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 1 13 0x14429a8) R3 5 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 1 14 0x81a5409) R3 5 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 2 1 15 0x42c7)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 1 16 0x54a490a4)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 1 15 0x15280908) R4 5 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 1 15 0x2aa26a62) R4 5 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 1 15 0x246480a4)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 1 16 0xa58a8516)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 1 13 0x180022a) R5 5 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 1 14 0x886aa12) R5 5 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 1 15 0x1611941a)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 1 16 0x4009986a)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 1 13 0x1009581) R6 5 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 1 14 0xa958a59) R6 5 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 1 15 0x20905820)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 1 16 0xa6546615)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 1 13 0x14a2684) R7 5 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 1 14 0xa004a0a) R7 5 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 1 16 0x60699256)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 1 15 0x19964116)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 1 13 0x18a0965) R8 5 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 1 13 0x2956645) R8 5 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 1 16 0x56148918)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 1 16 0x95942812)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 1 15 0x10a5919a) R9 5 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 1 15 0x2100a8a9) R9 5 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 1 16 0x9252486a)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 1 15 0x28889546)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 1 15 0x15285295) R10 5 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 1 14 0xa161665) R10 5 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 1 12 0xa95541)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 1 13 0x1518495)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 1 15 0x10486954) R11 5 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 1 12 0x908a11) R11 5 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 1 16 0x458a8092)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 1 15 0x2a6a2652)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (Digits.leaf [2, 1, 0, 0, 1, 1, 1]) R12 5 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 1 10 0x54840) R12 5 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 1 16 0x60850110)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 1 16 0x586a9488)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 1 15 0x1a048121) R13 5 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 1 15 0x12940414) R13 5 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 1 16 0x4a0094a8)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 1 16 0x8886962a)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 1 15 0x10989621) R14 5 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 1 15 0x29a298a4) R14 5 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (Digits.leaf [0, 1])
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 1 16 0x8968a080)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 1 15 0x19094690) R15 5 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 1 15 0x248aa658) R15 5 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 1 14 0xa512669) (Digits.leaf [2]) (encoded 2 1 0x101) (encoded 4 1 0x14409840) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 1 16 0xa6401654) (encoded 4 1 0x22646) (encoded 8 2 0x4a49a28b2e548a249) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 3 F 4 := by
  refine ⟨coprimeStep 3 4 F R4 (encodedSized 4 1 16 0xa92a2600) (encodedSized 4 1 16 0x5946562a) (encoded 4 1 0x29441a56) (encoded 4 0 0x46a5) (encoded 8 2 0x124a69a89a482500000000) frob4 (by decide) (by decide)⟩
theorem coprime8 : FrobCoprime 3 F 8 := by
  refine ⟨coprimeStep 3 8 F R8 (encodedSized 4 1 15 0x20905828) (encodedSized 4 1 16 0x4a620690) (encoded 4 1 0x9618216) (encoded 4 2 0x104050202420165) (encoded 4 2 0x1002410000400) frob8 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 16 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 16 (by decide) (by decide) (by decide) R16 frob16 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 8 at hle
  change d ∣ 16 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he8 : d = 8
  · subst d; exact coprime8
  interval_cases d <;> norm_num at *
end Factor30
