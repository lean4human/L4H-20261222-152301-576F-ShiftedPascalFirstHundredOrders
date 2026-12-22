import Encoded
open Polynomial ShiftedPascal.Dense
namespace RepairP41Order49Line72
def F : Digits := (Digits.leaf [16, 7, 1])
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 41 F 0 R0 := rootStep 41 _
def R1 : Digits := (Digits.leaf [34, 40])
theorem u1 : PowerClaim 41 F R0 1 R0 := powOneStep 41 _ _
def r1_2 : Digits := (Digits.leaf [25, 34])
theorem p1_2 : PowerClaim 41 F R0 2 r1_2 := by
  exact mulStep 41 F R0 R0 r1_2 (Digits.leaf [1]) R0 2 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [5, 4])
theorem p1_4 : PowerClaim 41 F R0 4 r1_4 := by
  exact mulStep 41 F r1_2 r1_2 r1_4 (Digits.leaf [8]) R0 2 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [18, 18])
theorem p1_5 : PowerClaim 41 F R0 5 r1_5 := by
  exact mulStep 41 F r1_4 R0 r1_5 (Digits.leaf [4]) R0 2 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (Digits.leaf [19, 20])
theorem p1_10 : PowerClaim 41 F R0 10 r1_10 := by
  exact mulStep 41 F r1_5 r1_5 r1_10 (Digits.leaf [37]) R0 2 5 5 10 (by decide) p1_5 p1_5 (by decide)
def r1_20 : Digits := (Digits.leaf [29, 10])
theorem p1_20 : PowerClaim 41 F R0 20 r1_20 := by
  exact mulStep 41 F r1_10 r1_10 r1_20 (Digits.leaf [31]) R0 2 10 10 20 (by decide) p1_10 p1_10 (by decide)
def r1_40 : Digits := (Digits.leaf [20, 3])
theorem p1_40 : PowerClaim 41 F R0 40 r1_40 := by
  exact mulStep 41 F r1_20 r1_20 r1_40 (Digits.leaf [18]) R0 2 20 20 40 (by decide) p1_20 p1_20 (by decide)
theorem p1_41 : PowerClaim 41 F R0 41 R1 := by
  exact mulStep 41 F r1_40 R0 R1 (Digits.leaf [3]) R0 2 40 1 41 (by decide) p1_40 u1 (by decide)
theorem frob1 : FrobClaim 41 F 1 R1 :=
  powerStepAt 41 F R0 R1 0 1 (by decide) frob0 p1_41
def R2 : Digits := (Digits.leaf [0, 1])
theorem u2 : PowerClaim 41 F R1 1 R1 := powOneStep 41 _ _
def r2_2 : Digits := (Digits.leaf [33, 7])
theorem p2_2 : PowerClaim 41 F R1 2 r2_2 := by
  exact mulStep 41 F R1 R1 r2_2 (Digits.leaf [1]) R1 2 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (Digits.leaf [18, 37])
theorem p2_4 : PowerClaim 41 F R1 4 r2_4 := by
  exact mulStep 41 F r2_2 r2_2 r2_4 (Digits.leaf [8]) R1 2 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (Digits.leaf [15, 23])
theorem p2_5 : PowerClaim 41 F R1 5 r2_5 := by
  exact mulStep 41 F r2_4 R1 r2_5 (Digits.leaf [4]) R1 2 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (Digits.leaf [2, 21])
theorem p2_10 : PowerClaim 41 F R1 10 r2_10 := by
  exact mulStep 41 F r2_5 r2_5 r2_10 (Digits.leaf [37]) R1 2 5 5 10 (by decide) p2_5 p2_5 (by decide)
def r2_20 : Digits := (Digits.leaf [0, 31])
theorem p2_20 : PowerClaim 41 F R1 20 r2_20 := by
  exact mulStep 41 F r2_10 r2_10 r2_20 (Digits.leaf [31]) R1 2 10 10 20 (by decide) p2_10 p2_10 (by decide)
def r2_40 : Digits := (Digits.leaf [40, 38])
theorem p2_40 : PowerClaim 41 F R1 40 r2_40 := by
  exact mulStep 41 F r2_20 r2_20 r2_40 (Digits.leaf [18]) R1 2 20 20 40 (by decide) p2_20 p2_20 (by decide)
theorem p2_41 : PowerClaim 41 F R1 41 R2 := by
  exact mulStep 41 F r2_40 R1 R2 (Digits.leaf [3]) R1 2 40 1 41 (by decide) p2_40 u2 (by decide)
theorem frob2 : FrobClaim 41 F 2 R2 :=
  powerStepAt 41 F R1 R2 1 2 (by decide) frob1 p2_41
theorem coprime1 : FrobCoprime 41 F 1 := by
  refine ⟨coprimeStep 41 1 F R1 (Digits.leaf [34, 39]) (Digits.leaf [36, 22]) (Digits.leaf [38]) (Digits.leaf []) (Digits.leaf [15, 46, 20]) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 41 F.flat).Monic ∧ Irreducible (asPoly 41 F.flat) ∧
    (asPoly 41 F.flat).natDegree = 2 := by
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  apply certifyPackedFactor 41 F 2 (by decide) (by decide) (by decide) R2 frob2 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 1 at hle
  change d ∣ 2 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  all_goals interval_cases d <;> norm_num at *
end RepairP41Order49Line72
