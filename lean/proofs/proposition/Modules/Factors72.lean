import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor214
def F : Digits := (encodedSized 2 2 19 0x4bb11)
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
def R5 : Digits := (encodedSized 2 1 15 0x564c)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 15 0x4a8c) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 18 0x35bc7)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 11 0x4e7) 5 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 18 0x33f88)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 17 0x1644d) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 18 0x2683b)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 17 0x161cb) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 1 14 0x30e5)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 17 0x12fa0) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 18 0x2e371)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 9 0x160) 5 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 18 0x34911)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 17 0x13d10) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 17 0x1bf67)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 17 0x16406) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 18 0x370cd)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 1 15 0x5958) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 1 16 0x9e65)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 17 0x16574) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 18 0x2fb0f)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 1 13 0x12fe) 5 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 18 0x3f19d)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 17 0x13d48) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 17 0x19af6)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 17 0x177d7) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (Digits.leaf [0, 1])
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 1 15 0x5876) 6 17 18 (by decide) frob17 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 17 0x1cb78) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x304e0) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 1 15 0x43c8) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x480) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 18 0x2d06b) (encoded 2 0 0xa7) (encoded 2 2 0x1ffe21) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 2 18 0x35bc5) (encodedSized 2 2 17 0x1411d) (encoded 2 1 0xf928) (encoded 4 2 0x461840000000000) (encoded 4 2 0x110651110) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 1 14 0x30e7) (encodedSized 2 2 18 0x39306) (encoded 2 1 0x1063) (encoded 2 1 0x1021) (encoded 4 2 0x500240450014050) frob9 (by decide) (by decide)⟩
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
end Factor214

namespace Factor215
def F : Digits := (encodedSized 2 2 19 0x56979)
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
def R5 : Digits := (encodedSized 2 1 16 0xc347)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 15 0x53ef) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 1 16 0xbe31)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 13 0x11c4) 5 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 1 15 0x4c1e)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 13 0x15f7) 5 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 1 16 0xe6d3)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 1 11 0x52f) 5 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 18 0x3415b)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 13 0x108e) 5 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 17 0x1c670)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 17 0x1196d) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 17 0x1b4fe)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 1 15 0x422e) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 18 0x28401)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 1 15 0x460d) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 1 13 0x1fb3)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 17 0x15b42) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 1 16 0xa0ce)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (Digits.leaf [1, 1, 0, 0, 0, 0, 1]) 5 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 17 0x1fc80)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 1 13 0x15b4) 5 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 18 0x2ba4f)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 1 15 0x4327) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 18 0x398cb)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 17 0x15a4e) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (Digits.leaf [0, 1])
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 17 0x108ef) 6 17 18 (by decide) frob17 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 17 0x19394) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x20600) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 18 0x3c07a) (Digits.leaf [1, 0, 1, 1]) (encoded 2 2 0x16949) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 18 0x3afe6) (encoded 2 0 0xd5) (encoded 4 2 0x121045515501) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 1 16 0xbe33) (encodedSized 2 2 18 0x34fe2) (encoded 2 1 0x66ef) (encoded 4 1 0x18055541) (encoded 2 2 0x24700000) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 2 18 0x34159) (encodedSized 2 2 18 0x331ef) (encoded 2 2 0x13336) (encoded 2 2 0xc04b000) (encoded 2 3 0x200000848) frob9 (by decide) (by decide)⟩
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
end Factor215

namespace Factor216
def F : Digits := (encodedSized 2 2 19 0x58339)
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
def R5 : Digits := (encodedSized 2 1 16 0xfa71)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 15 0x5c89) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 1 16 0xa923)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 13 0x13d2) 5 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 1 15 0x45ea)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 13 0x1647) 5 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 1 15 0x4d91)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 1 11 0x5cd) 5 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 1 16 0xe2eb)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 11 0x5da) 5 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 18 0x2baa4)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 13 0x1399) 5 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 17 0x187fe)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 17 0x1643e) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 18 0x2fd93)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 1 15 0x4baf) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 1 13 0x1807)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 17 0x161f2) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 18 0x252d6)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (Digits.leaf [1, 1, 0, 1, 0, 0, 1]) 5 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 18 0x2451d)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 17 0x177b1) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 18 0x3f140)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 17 0x177e9) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 18 0x38691)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 17 0x13d69) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (Digits.leaf [0, 1])
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 17 0x1398b) 6 17 18 (by decide) frob17 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 17 0x1bf74) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x27cc0) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 1 15 0x527c) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x24c0) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 1 15 0x6c7b) (Digits.leaf [1, 1, 1, 1, 1]) (encoded 2 2 0x1f07f9) (encoded 2 1 0x4000) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 1 16 0xa921) (encodedSized 2 2 17 0x1dfaa) (encoded 2 1 0x3ea3) (encoded 2 2 0x1002a631) (encoded 2 2 0x1d00000) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 1 16 0xe2e9) (encodedSized 2 1 14 0x3d93) (encoded 2 1 0x41a) (Digits.leaf []) (encoded 4 2 0x55551aa8504000) frob9 (by decide) (by decide)⟩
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
end Factor216
