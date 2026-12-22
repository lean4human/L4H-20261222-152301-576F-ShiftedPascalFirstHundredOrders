import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor67
def F : Digits := (encodedSized 2 2 19 0x6617d)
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
def R5 : Digits := (encodedSized 2 2 17 0x1008f)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 15 0x786b) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 17 0x140da)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 15 0x786b) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 18 0x2db45)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 15 0x7fed) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 17 0x1478f)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 17 0x1f856) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 18 0x28d5a)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 15 0x7feb) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 18 0x2e782)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 17 0x1ffae) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 1 16 0xd41a)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 17 0x1f9d6) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 18 0x329a3)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 1 13 0x19e3) 5 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 17 0x1aee0)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 17 0x19839) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 17 0x17268)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 1 15 0x6788) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 18 0x241f9)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 1 15 0x7e75) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 1 16 0xbc8e)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 17 0x1e62b) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 18 0x36b16)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 1 13 0x1f9a) 5 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (Digits.leaf [0, 1])
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 17 0x19fbe) 6 17 18 (by decide) frob17 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 17 0x1106a) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 0 0x80) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 18 0x3e64f) (Digits.leaf [1, 1, 0, 1]) (encoded 2 1 0x369) (encoded 2 1 0x400) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 17 0x12fdc) (encoded 2 0 0x75) (encoded 4 2 0x515004166511) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 2 17 0x140d8) (encodedSized 2 1 16 0x85f5) (encoded 2 1 0x32f5) (encoded 4 2 0x1054415885155511) (Digits.leaf []) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 2 18 0x28d58) (encodedSized 2 2 18 0x3c231) (encoded 2 2 0x10695) (encoded 2 2 0x576f5) (encoded 2 3 0x186180000) frob9 (by decide) (by decide)⟩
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
end Factor67

namespace Factor68
def F : Digits := (encodedSized 2 2 19 0x6ff45)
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
def R5 : Digits := (encodedSized 2 1 16 0xa65c)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 15 0x72ec) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 17 0x1f67e)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 13 0x1d76) 5 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 17 0x1ad0a)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 15 0x68c6) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 17 0x14d1f)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 1 15 0x6f87) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 1 15 0x62a8)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 15 0x75d9) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 18 0x3bc34)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 11 0x6e4) 5 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 1 16 0xe201)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 17 0x1a445) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 18 0x3d1e2)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 1 13 0x1a5f) 5 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 18 0x3bb93)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 17 0x1a2bb) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 18 0x3a58a)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 17 0x1a443) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 1 15 0x6703)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 17 0x1a42b) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 18 0x204aa)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 1 11 0x6e3) 5 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 18 0x221ef)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 17 0x1cbb7) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (Digits.leaf [0, 1])
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 17 0x1ca7b) 6 17 18 (by decide) frob17 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 17 0x12a9e) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 0 0x38) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 18 0x3b8ab) (Digits.leaf [1, 1, 0, 1]) (encoded 2 2 0x4fe09) (Digits.leaf [0, 0, 0, 0, 1]) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 18 0x36468) (encoded 2 0 0x85) (encoded 2 2 0x1bb705) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 2 17 0x1f67c) (encodedSized 2 2 18 0x32cca) (encoded 2 1 0xe9ed) (encoded 4 2 0x106451864410011) (Digits.leaf []) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 1 15 0x62aa) (encodedSized 2 2 17 0x1736d) (encoded 2 1 0x15ef) (encoded 4 2 0x6577666510011) (Digits.leaf []) frob9 (by decide) (by decide)⟩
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
end Factor68

namespace Factor69
def F : Digits := (encodedSized 2 2 19 0x73edf)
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
def R5 : Digits := (encodedSized 2 2 18 0x2fb8d)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 15 0x6eb7) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 17 0x1007c)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 17 0x1a657) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 18 0x2eedd)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 15 0x6eb7) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 17 0x18ba4)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 17 0x1a63f) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 17 0x13710)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 15 0x7500) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 18 0x3535c)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 15 0x6f64) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 1 13 0x1174)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 17 0x1d2ec) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 18 0x2090a)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (Digits.leaf [0, 1, 1, 1, 0, 1, 1]) 5 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 1 16 0xf578)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 17 0x1bac4) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 17 0x1184c)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 1 13 0x1c94) 5 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 18 0x2afae)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 1 15 0x6ec2) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 17 0x1ea98)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 17 0x1a0d4) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 18 0x34baf)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 1 15 0x7251) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (Digits.leaf [0, 1])
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 17 0x1d299) 6 17 18 (by decide) frob17 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 17 0x17525) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0xc000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 18 0x367ac) (Digits.leaf [1, 1, 0, 1]) (encoded 2 2 0x934bf) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 18 0x23c89) (encoded 2 0 0xd5) (encoded 4 2 0x1515a5969a551) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 2 17 0x1007e) (encodedSized 2 2 17 0x1dbb6) (encoded 2 1 0x474f) (encoded 4 2 0x65559156540155) (Digits.leaf []) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 2 17 0x13712) (encodedSized 2 2 18 0x3948e) (encoded 2 1 0x9827) (encoded 4 2 0x142456055555) (encoded 2 2 0x6100000) frob9 (by decide) (by decide)⟩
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
end Factor69
