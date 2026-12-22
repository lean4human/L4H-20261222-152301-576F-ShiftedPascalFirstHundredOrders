import Encoded
open Polynomial ShiftedPascal.Dense
namespace RepairP41Order49Line76
def F : Digits := (Digits.leaf [15, 38, 24, 8, 1])
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 41 F 0 R0 := rootStep 41 _
def R1 : Digits := (Digits.leaf [18, 26, 25, 12])
theorem u1 : PowerClaim 41 F R0 1 R0 := powOneStep 41 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 41 F R0 2 r1_2 := by
  exact mulStep 41 F R0 R0 r1_2 (Digits.leaf []) R0 3 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [26, 3, 17, 33])
theorem p1_4 : PowerClaim 41 F R0 4 r1_4 := by
  exact mulStep 41 F r1_2 r1_2 r1_4 (Digits.leaf [1]) R0 3 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [38, 2, 31, 40])
theorem p1_5 : PowerClaim 41 F R0 5 r1_5 := by
  exact mulStep 41 F r1_4 R0 r1_5 (Digits.leaf [33]) R0 3 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (Digits.leaf [0, 23, 5, 37])
theorem p1_10 : PowerClaim 41 F R0 10 r1_10 := by
  exact mulStep 41 F r1_5 r1_5 r1_10 (Digits.leaf [17, 12, 1]) R0 3 5 5 10 (by decide) p1_5 p1_5 (by decide)
def r1_20 : Digits := (Digits.leaf [39, 3, 36, 34])
theorem p1_20 : PowerClaim 41 F R0 20 r1_20 := by
  exact mulStep 41 F r1_10 r1_10 r1_20 (Digits.leaf [22, 37, 16]) R0 3 10 10 20 (by decide) p1_10 p1_10 (by decide)
def r1_40 : Digits := (Digits.leaf [5, 29, 27, 7])
theorem p1_40 : PowerClaim 41 F R0 40 r1_40 := by
  exact mulStep 41 F r1_20 r1_20 r1_40 (Digits.leaf [30, 6, 8]) R0 3 20 20 40 (by decide) p1_20 p1_20 (by decide)
theorem p1_41 : PowerClaim 41 F R0 41 R1 := by
  exact mulStep 41 F r1_40 R0 R1 (Digits.leaf [7]) R0 3 40 1 41 (by decide) p1_40 u1 (by decide)
theorem frob1 : FrobClaim 41 F 1 R1 :=
  powerStepAt 41 F R0 R1 0 1 (by decide) frob0 p1_41
def R2 : Digits := (Digits.leaf [6, 24, 39, 6])
theorem u2 : PowerClaim 41 F R1 1 R1 := powOneStep 41 _ _
def r2_2 : Digits := (Digits.leaf [30, 17, 12, 36])
theorem p2_2 : PowerClaim 41 F R1 2 r2_2 := by
  exact mulStep 41 F R1 R1 r2_2 (Digits.leaf [36, 22, 21]) R1 3 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (Digits.leaf [16, 19, 39, 17])
theorem p2_4 : PowerClaim 41 F R1 4 r2_4 := by
  exact mulStep 41 F r2_2 r2_2 r2_4 (Digits.leaf [7, 8, 25]) R1 3 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (Digits.leaf [20, 23, 23, 31])
theorem p2_5 : PowerClaim 41 F R1 5 r2_5 := by
  exact mulStep 41 F r2_4 R1 r2_5 (Digits.leaf [37, 40, 40]) R1 3 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (Digits.leaf [31, 17, 23, 38])
theorem p2_10 : PowerClaim 41 F R1 10 r2_10 := by
  exact mulStep 41 F r2_5 r2_5 r2_10 (Digits.leaf [0, 11, 18]) R1 3 5 5 10 (by decide) p2_5 p2_5 (by decide)
def r2_20 : Digits := (Digits.leaf [25, 37, 10, 6])
theorem p2_20 : PowerClaim 41 F R1 20 r2_20 := by
  exact mulStep 41 F r2_10 r2_10 r2_20 (Digits.leaf [5, 36, 9]) R1 3 10 10 20 (by decide) p2_10 p2_10 (by decide)
def r2_40 : Digits := (Digits.leaf [25, 21, 29, 22])
theorem p2_40 : PowerClaim 41 F R1 40 r2_40 := by
  exact mulStep 41 F r2_20 r2_20 r2_40 (Digits.leaf [40, 37, 36]) R1 3 20 20 40 (by decide) p2_20 p2_20 (by decide)
theorem p2_41 : PowerClaim 41 F R1 41 R2 := by
  exact mulStep 41 F r2_40 R1 R2 (Digits.leaf [5, 16, 18]) R1 3 40 1 41 (by decide) p2_40 u2 (by decide)
theorem frob2 : FrobClaim 41 F 2 R2 :=
  powerStepAt 41 F R1 R2 1 2 (by decide) frob1 p2_41
def R3 : Digits := (Digits.leaf [9, 31, 18, 23])
theorem u3 : PowerClaim 41 F R2 1 R2 := powOneStep 41 _ _
def r3_2 : Digits := (Digits.leaf [40, 39, 9, 11])
theorem p3_2 : PowerClaim 41 F R2 2 r3_2 := by
  exact mulStep 41 F R2 R2 r3_2 (Digits.leaf [38, 16, 36]) R2 3 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (Digits.leaf [11, 31, 18, 26])
theorem p3_4 : PowerClaim 41 F R2 4 r3_4 := by
  exact mulStep 41 F r3_2 r3_2 r3_4 (Digits.leaf [13, 9, 39]) R2 3 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (Digits.leaf [17, 21, 18, 18])
theorem p3_5 : PowerClaim 41 F R2 5 r3_5 := by
  exact mulStep 41 F r3_4 R2 r3_5 (Digits.leaf [6, 38, 33]) R2 3 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (Digits.leaf [2, 26, 37, 1])
theorem p3_10 : PowerClaim 41 F R2 10 r3_10 := by
  exact mulStep 41 F r3_5 r3_5 r3_10 (Digits.leaf [0, 24, 37]) R2 3 5 5 10 (by decide) p3_5 p3_5 (by decide)
def r3_20 : Digits := (Digits.leaf [7, 40, 36, 37])
theorem p3_20 : PowerClaim 41 F R2 20 r3_20 := by
  exact mulStep 41 F r3_10 r3_10 r3_20 (Digits.leaf [8, 25, 1]) R2 3 10 10 20 (by decide) p3_10 p3_10 (by decide)
def r3_40 : Digits := (Digits.leaf [2, 28, 16, 28])
theorem p3_40 : PowerClaim 41 F R2 40 r3_40 := by
  exact mulStep 41 F r3_20 r3_20 r3_40 (Digits.leaf [25, 35, 16]) R2 3 20 20 40 (by decide) p3_20 p3_20 (by decide)
theorem p3_41 : PowerClaim 41 F R2 41 R3 := by
  exact mulStep 41 F r3_40 R2 R3 (Digits.leaf [33, 8, 4]) R2 3 40 1 41 (by decide) p3_40 u3 (by decide)
theorem frob3 : FrobClaim 41 F 3 R3 :=
  powerStepAt 41 F R2 R3 2 3 (by decide) frob2 p3_41
def R4 : Digits := (Digits.leaf [0, 1])
theorem u4 : PowerClaim 41 F R3 1 R3 := powOneStep 41 _ _
def r4_2 : Digits := (Digits.leaf [28, 26, 19, 35])
theorem p4_2 : PowerClaim 41 F R3 2 r4_2 := by
  exact mulStep 41 F R3 R3 r4_2 (Digits.leaf [9, 40, 37]) R3 3 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (Digits.leaf [2, 29, 8, 6])
theorem p4_4 : PowerClaim 41 F R3 4 r4_4 := by
  exact mulStep 41 F r4_2 r4_2 r4_4 (Digits.leaf [33, 17, 36]) R3 3 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (Digits.leaf [33, 36, 10, 34])
theorem p4_5 : PowerClaim 41 F R3 5 r4_5 := by
  exact mulStep 41 F r4_4 R3 r4_5 (Digits.leaf [40, 8, 15]) R3 3 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (Digits.leaf [22, 16, 17, 6])
theorem p4_10 : PowerClaim 41 F R3 10 r4_10 := by
  exact mulStep 41 F r4_5 r4_5 r4_10 (Digits.leaf [11, 1, 8]) R3 3 5 5 10 (by decide) p4_5 p4_5 (by decide)
def r4_20 : Digits := (Digits.leaf [3, 2, 0, 5])
theorem p4_20 : PowerClaim 41 F R3 20 r4_20 := by
  exact mulStep 41 F r4_10 r4_10 r4_20 (Digits.leaf [2, 39, 36]) R3 3 10 10 20 (by decide) p4_10 p4_10 (by decide)
def r4_40 : Digits := (Digits.leaf [2, 4, 10, 25])
theorem p4_40 : PowerClaim 41 F R3 40 r4_40 := by
  exact mulStep 41 F r4_20 r4_20 r4_40 (Digits.leaf [36, 5, 25]) R3 3 20 20 40 (by decide) p4_20 p4_20 (by decide)
theorem p4_41 : PowerClaim 41 F R3 41 R4 := by
  exact mulStep 41 F r4_40 R3 R4 (Digits.leaf [34, 16, 1]) R3 3 40 1 41 (by decide) p4_40 u4 (by decide)
theorem frob4 : FrobClaim 41 F 4 R4 :=
  powerStepAt 41 F R3 R4 3 4 (by decide) frob3 p4_41
theorem coprime1 : FrobCoprime 41 F 1 := by
  refine ⟨coprimeStep 41 1 F R1 (Digits.leaf [18, 25, 25, 12]) (Digits.leaf [8, 21, 7, 19]) (Digits.leaf [15, 6, 23]) (Digits.leaf [2, 2, 2]) (encoded 16 0 0x5970000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 41 F 2 := by
  refine ⟨coprimeStep 41 2 F R2 (Digits.leaf [6, 23, 39, 6]) (Digits.leaf [35, 24, 1, 37]) (Digits.leaf [3, 1, 17]) (Digits.leaf []) (encoded 64 0 0x580f466504) frob2 (by decide) (by decide)⟩
theorem certified : (asPoly 41 F.flat).Monic ∧ Irreducible (asPoly 41 F.flat) ∧
    (asPoly 41 F.flat).natDegree = 4 := by
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  apply certifyPackedFactor 41 F 4 (by decide) (by decide) (by decide) R4 frob4 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 2 at hle
  change d ∣ 4 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  interval_cases d <;> norm_num at *
end RepairP41Order49Line76
