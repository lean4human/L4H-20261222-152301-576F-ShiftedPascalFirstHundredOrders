import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor142
def F : Digits := (encodedSized 2 1 16 0x9141)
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
def R4 : Digits := (encodedSized 2 1 14 0x2282)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf [0, 1]) 5 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 1 14 0x2e7d)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 12 0x939) 5 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 1 13 0x115f)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 12 0x98e) 5 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 1 14 0x2e9b)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 10 0x24e) 5 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 1 15 0x454b)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 1 12 0x98e) 5 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 1 14 0x38e0)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 14 0x24e5) 5 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 1 14 0x3b2f)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 12 0xbef) 5 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 1 15 0x52b1)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 1 12 0xbe4) 5 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 1 14 0x2407)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 1 14 0x2686) 5 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 1 13 0x1801)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 1 12 0x914) 5 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 1 13 0x1a1e)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 1 10 0x2df) 5 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (Digits.leaf [0, 1])
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 1 10 0x2d6) 5 14 15 (by decide) frob14 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 1 14 0x3860) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x6080) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 1 13 0x18fb) (encoded 2 0 0x37) (encoded 2 2 0x30401) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 1 14 0x2e7f) (encodedSized 2 1 15 0x549a) (encoded 2 1 0x11b7) (Digits.leaf [1]) (encoded 4 2 0x4441565545540) frob5 (by decide) (by decide)⟩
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
end Factor142

namespace Factor143
def F : Digits := (encodedSized 2 1 16 0x9a9d)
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
def R4 : Digits := (encodedSized 2 1 14 0x353a)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf [0, 1]) 5 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 1 12 0xc23)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 12 0xbc3) 5 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 1 14 0x3b53)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (Digits.leaf [0, 1, 1, 1, 1, 1, 0, 1]) 5 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 1 15 0x6941)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 12 0xb74) 5 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 1 15 0x4ed2)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 1 14 0x2f07) 5 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 1 13 0x1cb8)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 14 0x26ac) 5 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 1 14 0x2e6b)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 10 0x2df) 5 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 1 9 0x1a8)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 1 12 0x931) 5 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 1 15 0x717a)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (Digits.leaf [0, 1]) 5 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 1 14 0x2c52)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 1 14 0x2dfe) 5 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 1 15 0x4a9c)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 1 12 0x938) 5 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (Digits.leaf [0, 1])
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 1 14 0x268a) 5 14 15 (by decide) frob14 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 1 14 0x3b3a) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x6460) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 1 15 0x77d8) (encoded 2 0 0xfd) (encoded 4 2 0x555559a551) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 1 12 0xc21) (encodedSized 2 1 15 0x66cd) (encoded 2 1 0x5bc) (encoded 2 2 0x4bdff0) (encoded 2 2 0x1000000) frob5 (by decide) (by decide)⟩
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
end Factor143

namespace Factor144
def F : Digits := (encodedSized 2 1 16 0xa453)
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
def R4 : Digits := (encodedSized 2 1 15 0x48a6)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf [0, 1]) 5 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 1 14 0x232a)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 14 0x2b0a) 5 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 1 14 0x2937)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 12 0xae1) 5 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 1 13 0x1aca)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 12 0xa45) 5 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 1 15 0x4806)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 1 10 0x21e) 5 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 1 15 0x672a)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 14 0x2b0a) 5 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 1 15 0x5296)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 14 0x216e) 5 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 1 14 0x3e68)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 1 14 0x2914) 5 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 1 15 0x47e4)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 1 12 0x8dc) 5 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 1 12 0xd29)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 1 14 0x2b87) 5 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 1 15 0x5078)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (Digits.leaf [1, 1, 1, 0, 0, 0, 0, 1]) 5 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (Digits.leaf [0, 1])
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 1 14 0x291e) 5 14 15 (by decide) frob14 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 1 14 0x31e7) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x438c) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 1 13 0x19eb) (encoded 2 0 0x3d) (encoded 2 2 0x68479) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 1 14 0x2328) (encodedSized 2 1 14 0x243d) (encoded 2 1 0xb57) (encoded 2 2 0x12ad457) (encoded 2 2 0x42000) frob5 (by decide) (by decide)⟩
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
end Factor144
