import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor160
def F : Digits := (encodedSized 2 2 27 0x6bfcf09)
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
def R5 : Digits := (encodedSized 2 2 26 0x2c9becf)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (Digits.leaf [1, 1, 1, 0, 1, 1, 1]) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 24 0xc7805d)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 25 0x1c5ba48) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 26 0x3278e21)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 21 0x1a88f0) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 25 0x1cba3e3)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 25 0x1a93a72) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 25 0x10a3f28)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 23 0x6d5805) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 17 0x1f2a6)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 23 0x77d656) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 26 0x20f2318)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (Digits.leaf [0, 0, 1, 1, 0, 1, 1]) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 23 0x78f0f7)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 25 0x1df32cf) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 26 0x3673ad0)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 19 0x6c9ad) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 26 0x3afd681)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 25 0x1ae46c9) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 25 0x1f87ad0)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 25 0x1b4d519) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 26 0x22026f4)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 23 0x6cf154) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 24 0xdb55d0)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 25 0x1def6c0) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 24 0xef23de)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 21 0x1ae5ae) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 26 0x2d837db)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 21 0x1b4a37) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 2 25 0x1262bed)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 25 0x1c5cde8) 6 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 2 26 0x38c4728)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 2 23 0x7613f1) 6 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 2 26 0x28620ed)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 25 0x1b50b85) 6 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 26 0x2f8eb25)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 2 25 0x1c2ddd4) 6 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 2 25 0x1191912)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 25 0x1c412db) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 2 25 0x1ae4399)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 2 23 0x77a035) 6 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (Digits.leaf [0, 1])
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 23 0x6bfc9b) 6 25 26 (by decide) frob25 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 25 0x1355d7c) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x4030f0) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 26 0x391d9a1) (Digits.leaf [1, 1, 0, 1]) (encoded 2 2 0x4fe4c09) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime13 : FrobCoprime 2 F 13 := by
  refine ⟨coprimeStep 2 13 F R13 (encodedSized 2 2 26 0x3673ad2) (encodedSized 2 2 22 0x366101) (encoded 2 2 0x1aed8b) (encoded 8 3 0x200a29145448968a492248481000201) (encoded 2 3 0x40000000000) frob13 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 26 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 26 (by decide) (by decide) (by decide) R26 frob26 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 13 at hle
  change d ∣ 26 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he13 : d = 13
  · subst d; exact coprime13
  interval_cases d <;> norm_num at *
end Factor160

namespace Factor161
def F : Digits := (encodedSized 2 2 27 0x6d61b11)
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
def R5 : Digits := (encodedSized 2 2 26 0x2241770)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (Digits.leaf [0, 0, 0, 0, 1, 1, 1]) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 25 0x16e19c6)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 25 0x1c27ca6) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 26 0x295fd1e)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 23 0x7639aa) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 25 0x126f1ff)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 25 0x1dff41b) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 26 0x2789d8e)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 23 0x712b6b) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 25 0x16d5ac5)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 25 0x1c51981) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 26 0x37cdbef)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 23 0x76381e) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 26 0x3da9819)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 25 0x1b5f08c) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 26 0x25c61ce)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 25 0x1a80e7f) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 22 0x2a90a9)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 25 0x1c4dd2d) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 25 0x161bbdd)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 17 0x1de5c) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 23 0x688a70)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 23 0x762331) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 26 0x2725a8f)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 19 0x6d17f) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 25 0x1549417)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 25 0x1c50462) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 26 0x2be8f8d)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 23 0x779718) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 2 21 0x1a07ac)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 25 0x1de2a2d) 6 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 2 24 0x891226)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 1 15 0x6d16) 6 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 2 23 0x6cf17e)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 21 0x1c27ca) 6 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 26 0x3c6f553)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 2 19 0x6d677) 6 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 2 25 0x18af887)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 25 0x1a865a2) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 2 26 0x31fef02)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 2 23 0x6cc867) 6 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (Digits.leaf [0, 1])
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 25 0x1b33c66) 6 25 26 (by decide) frob25 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 25 0x126fb78) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x9e4e0) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 26 0x2ee2f1e) (Digits.leaf [1, 0, 1, 1]) (encoded 2 2 0x12100801) (encoded 2 0 0x20) frob2 (by decide) (by decide)⟩
theorem coprime13 : FrobCoprime 2 F 13 := by
  refine ⟨coprimeStep 2 13 F R13 (encodedSized 2 2 26 0x25c61cc) (encodedSized 2 2 25 0x17384c1) (encoded 2 2 0xd77a1d) (encoded 4 3 0x10441552584642a0541800101) (encoded 2 2 0x80000) frob13 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 26 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 26 (by decide) (by decide) (by decide) R26 frob26 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 13 at hle
  change d ∣ 26 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he13 : d = 13
  · subst d; exact coprime13
  interval_cases d <;> norm_num at *
end Factor161

namespace Factor162
def F : Digits := (encodedSized 2 2 27 0x79b166f)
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
def R5 : Digits := (encodedSized 2 2 26 0x366352d)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (Digits.leaf [1, 1, 1, 0, 0, 1, 1]) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 25 0x1d44ef3)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 25 0x1feac46) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 25 0x132a810)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 23 0x7849af) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 26 0x21c36b5)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 23 0x66444f) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 26 0x35fbd63)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 25 0x19e8a36) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 26 0x37ce462)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 25 0x1ff4c99) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 26 0x2fc1dc8)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 25 0x1fed394) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 26 0x330f764)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 25 0x180802c) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 23 0x549628)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 25 0x1f8b7c8) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 26 0x36441d2)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 19 0x61a16) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 24 0xab80c1)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 25 0x1feaddf) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 25 0x1304775)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 21 0x1869dc) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 24 0xd47a24)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 23 0x6645cf) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 25 0x1a8efe7)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 21 0x1ff529) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 23 0x7deda6)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 23 0x7fd4a5) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 2 26 0x32340fd)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 19 0x79d6b) 6 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 2 26 0x23994f2)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 2 25 0x1f8d195) 6 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 2 26 0x311d744)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 25 0x19f12c0) 6 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 24 0xfaf0e4)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 2 25 0x1f9295c) 6 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 2 26 0x3034828)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 21 0x1e75c8) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 2 26 0x22a846d)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 2 25 0x1f94f67) 6 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (Digits.leaf [0, 1])
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 25 0x19f7485) 6 25 26 (by decide) frob25 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 25 0x14486ed) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x990) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 26 0x210e3bd) (Digits.leaf [1, 0, 1, 1]) (encoded 2 2 0x1ed8102d) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime13 : FrobCoprime 2 F 13 := by
  refine ⟨coprimeStep 2 13 F R13 (encodedSized 2 2 23 0x54962a) (encodedSized 2 2 24 0xb5a291) (encoded 2 2 0xd516d) (encoded 4 3 0x11044114615565895866551) (encoded 2 3 0x200000000) frob13 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 26 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 26 (by decide) (by decide) (by decide) R26 frob26 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 13 at hle
  change d ∣ 26 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he13 : d = 13
  · subst d; exact coprime13
  interval_cases d <;> norm_num at *
end Factor162
