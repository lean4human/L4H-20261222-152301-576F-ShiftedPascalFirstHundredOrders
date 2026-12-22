import RepairP11Order76Line95
import Factors50
import Factors51
import Factors52
import PackedAssembly
import RowsP11
import RowsP2
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order76

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1]).natDegree = deg [1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1]).natDegree = deg [1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 1]).natDegree = deg [1, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 1, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1]).natDegree = deg [1, 1, 0, 0, 0, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 0, 0, 1, 1, 0, 1] (by decide)
theorem factor1_6 : (asPoly 2 [1, 0, 0, 0, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 1, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 1, 1, 1, 0, 1]).natDegree = deg [1, 0, 0, 0, 1, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 0, 1, 1, 1, 0, 1] (by decide)
theorem factor1_7 : (asPoly 2 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1]).natDegree = deg [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1] := by
  exact certifiedToList 2 24 Factor148.F [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1] (by decide) (by decide) Factor148.certified
theorem factor1_8 : (asPoly 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1]).natDegree = deg [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1] := by
  exact certifiedToList 2 24 Factor149.F [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1] (by decide) (by decide) Factor149.certified
theorem product1 : factorsProduct 2 [[1, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 1, 1, 1, 1], [1, 1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1, 0, 1], [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1]] = RowsP2.row76 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 1, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 2, 2, 1]) ∧ (asPoly 3 [2, 1, 2, 2, 1]).natDegree = deg [2, 1, 2, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 2, 2, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 0, 2, 0, 1, 0, 0, 1, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 2, 0, 1, 0, 0, 1, 2, 1]) ∧ (asPoly 3 [1, 0, 2, 0, 1, 0, 0, 1, 2, 1]).natDegree = deg [1, 0, 2, 0, 1, 0, 0, 1, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 2, 0, 1, 0, 0, 1, 2, 1] (by decide)
theorem factor2_3 : (asPoly 3 [1, 2, 2, 1, 1, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 0, 2, 0, 0, 1, 0, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 2, 1, 1, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 0, 2, 0, 0, 1, 0, 1, 1, 1, 0, 1]) ∧ (asPoly 3 [1, 2, 2, 1, 1, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 0, 2, 0, 0, 1, 0, 1, 1, 1, 0, 1]).natDegree = deg [1, 2, 2, 1, 1, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 0, 2, 0, 0, 1, 0, 1, 1, 1, 0, 1] := by
  exact certifiedToList 3 26 Factor150.F [1, 2, 2, 1, 1, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 0, 2, 0, 0, 1, 0, 1, 1, 1, 0, 1] (by decide) (by decide) Factor150.certified
theorem factor2_4 : (asPoly 3 [2, 1, 1, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 1, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 1, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 0, 1, 1, 1]) ∧ (asPoly 3 [2, 1, 1, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 1, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 0, 1, 1, 1]).natDegree = deg [2, 1, 1, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 1, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 0, 1, 1, 1] := by
  exact certifiedToList 3 37 Factor151.F [2, 1, 1, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 1, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 0, 1, 1, 1] (by decide) (by decide) Factor151.certified
theorem product2 : factorsProduct 3 [[2, 1, 2, 2, 1], [1, 0, 2, 0, 1, 0, 0, 1, 2, 1], [1, 2, 2, 1, 1, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 0, 2, 0, 0, 1, 0, 1, 1, 1, 0, 1], [2, 1, 1, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 1, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 0, 1, 1, 1]] = RowsP3.row76 := by
  decide

theorem factor3_1 : (asPoly 5 [2, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 0, 1]) ∧ (asPoly 5 [2, 0, 1]).natDegree = deg [2, 0, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 0, 1] (by decide)
theorem factor3_2 : (asPoly 5 [3, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 0, 1]) ∧ (asPoly 5 [3, 0, 1]).natDegree = deg [3, 0, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 0, 1] (by decide)
theorem factor3_3 : (asPoly 5 [4, 0, 0, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 0, 0, 3, 1]) ∧ (asPoly 5 [4, 0, 0, 3, 1]).natDegree = deg [4, 0, 0, 3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 0, 0, 3, 1] (by decide)
theorem factor3_4 : (asPoly 5 [4, 2, 4, 3, 1, 0, 4, 2, 2, 0, 2, 1, 0, 4, 3, 4, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 2, 4, 3, 1, 0, 4, 2, 2, 0, 2, 1, 0, 4, 3, 4, 4, 1]) ∧ (asPoly 5 [4, 2, 4, 3, 1, 0, 4, 2, 2, 0, 2, 1, 0, 4, 3, 4, 4, 1]).natDegree = deg [4, 2, 4, 3, 1, 0, 4, 2, 2, 0, 2, 1, 0, 4, 3, 4, 4, 1] := by
  exact certifiedToList 5 17 Factor152.F [4, 2, 4, 3, 1, 0, 4, 2, 2, 0, 2, 1, 0, 4, 3, 4, 4, 1] (by decide) (by decide) Factor152.certified
theorem factor3_5 : (asPoly 5 [1, 2, 3, 0, 0, 3, 3, 1, 1, 3, 0, 0, 1, 3, 3, 2, 0, 0, 0, 2, 1, 0, 2, 2, 1, 0, 0, 1, 1, 0, 4, 0, 3, 4, 0, 2, 4, 0, 3, 3, 0, 2, 3, 0, 3, 3, 4, 1, 3, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 2, 3, 0, 0, 3, 3, 1, 1, 3, 0, 0, 1, 3, 3, 2, 0, 0, 0, 2, 1, 0, 2, 2, 1, 0, 0, 1, 1, 0, 4, 0, 3, 4, 0, 2, 4, 0, 3, 3, 0, 2, 3, 0, 3, 3, 4, 1, 3, 0, 2, 1]) ∧ (asPoly 5 [1, 2, 3, 0, 0, 3, 3, 1, 1, 3, 0, 0, 1, 3, 3, 2, 0, 0, 0, 2, 1, 0, 2, 2, 1, 0, 0, 1, 1, 0, 4, 0, 3, 4, 0, 2, 4, 0, 3, 3, 0, 2, 3, 0, 3, 3, 4, 1, 3, 0, 2, 1]).natDegree = deg [1, 2, 3, 0, 0, 3, 3, 1, 1, 3, 0, 0, 1, 3, 3, 2, 0, 0, 0, 2, 1, 0, 2, 2, 1, 0, 0, 1, 1, 0, 4, 0, 3, 4, 0, 2, 4, 0, 3, 3, 0, 2, 3, 0, 3, 3, 4, 1, 3, 0, 2, 1] := by
  exact certifiedToList 5 51 Factor153.F [1, 2, 3, 0, 0, 3, 3, 1, 1, 3, 0, 0, 1, 3, 3, 2, 0, 0, 0, 2, 1, 0, 2, 2, 1, 0, 0, 1, 1, 0, 4, 0, 3, 4, 0, 2, 4, 0, 3, 3, 0, 2, 3, 0, 3, 3, 4, 1, 3, 0, 2, 1] (by decide) (by decide) Factor153.certified
theorem product3 : factorsProduct 5 [[2, 0, 1], [3, 0, 1], [4, 0, 0, 3, 1], [4, 2, 4, 3, 1, 0, 4, 2, 2, 0, 2, 1, 0, 4, 3, 4, 4, 1], [1, 2, 3, 0, 0, 3, 3, 1, 1, 3, 0, 0, 1, 3, 3, 2, 0, 0, 0, 2, 1, 0, 2, 2, 1, 0, 0, 1, 1, 0, 4, 0, 3, 4, 0, 2, 4, 0, 3, 3, 0, 2, 3, 0, 3, 3, 4, 1, 3, 0, 2, 1]] = RowsP5.row76 := by
  decide

theorem factor4_1 : (asPoly 11 [7, 1, 1]).Monic ∧
    Irreducible (asPoly 11 [7, 1, 1]) ∧ (asPoly 11 [7, 1, 1]).natDegree = deg [7, 1, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [7, 1, 1] (by decide)
theorem factor4_2 : (asPoly 11 [8, 1, 6, 2, 1, 4, 5, 2, 4, 8, 1]).Monic ∧
    Irreducible (asPoly 11 [8, 1, 6, 2, 1, 4, 5, 2, 4, 8, 1]) ∧ (asPoly 11 [8, 1, 6, 2, 1, 4, 5, 2, 4, 8, 1]).natDegree = deg [8, 1, 6, 2, 1, 4, 5, 2, 4, 8, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [8, 1, 6, 2, 1, 4, 5, 2, 4, 8, 1] (by decide)
theorem factor4_3 : (asPoly 11 [8, 0, 8, 9, 3, 10, 5, 3, 9, 3, 7, 4, 1, 10, 1]).Monic ∧
    Irreducible (asPoly 11 [8, 0, 8, 9, 3, 10, 5, 3, 9, 3, 7, 4, 1, 10, 1]) ∧ (asPoly 11 [8, 0, 8, 9, 3, 10, 5, 3, 9, 3, 7, 4, 1, 10, 1]).natDegree = deg [8, 0, 8, 9, 3, 10, 5, 3, 9, 3, 7, 4, 1, 10, 1] := by

  exact certifiedToList 11 14 RepairP11Order76Line95.F [8, 0, 8, 9, 3, 10, 5, 3, 9, 3, 7, 4, 1, 10, 1] (by decide) (by decide) RepairP11Order76Line95.certified
theorem factor4_4 : (asPoly 11 [4, 6, 5, 1, 8, 0, 8, 10, 5, 3, 10, 8, 3, 0, 7, 2, 1]).Monic ∧
    Irreducible (asPoly 11 [4, 6, 5, 1, 8, 0, 8, 10, 5, 3, 10, 8, 3, 0, 7, 2, 1]) ∧ (asPoly 11 [4, 6, 5, 1, 8, 0, 8, 10, 5, 3, 10, 8, 3, 0, 7, 2, 1]).natDegree = deg [4, 6, 5, 1, 8, 0, 8, 10, 5, 3, 10, 8, 3, 0, 7, 2, 1] := by
  exact certifiedToList 11 16 Factor154.F [4, 6, 5, 1, 8, 0, 8, 10, 5, 3, 10, 8, 3, 0, 7, 2, 1] (by decide) (by decide) Factor154.certified
theorem factor4_5 : (asPoly 11 [10, 8, 3, 6, 9, 1, 6, 6, 3, 10, 8, 8, 2, 2, 8, 7, 10, 4, 7, 6, 2, 5, 1, 3, 7, 1, 6, 8, 10, 2, 10, 8, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 11 [10, 8, 3, 6, 9, 1, 6, 6, 3, 10, 8, 8, 2, 2, 8, 7, 10, 4, 7, 6, 2, 5, 1, 3, 7, 1, 6, 8, 10, 2, 10, 8, 0, 1, 1]) ∧ (asPoly 11 [10, 8, 3, 6, 9, 1, 6, 6, 3, 10, 8, 8, 2, 2, 8, 7, 10, 4, 7, 6, 2, 5, 1, 3, 7, 1, 6, 8, 10, 2, 10, 8, 0, 1, 1]).natDegree = deg [10, 8, 3, 6, 9, 1, 6, 6, 3, 10, 8, 8, 2, 2, 8, 7, 10, 4, 7, 6, 2, 5, 1, 3, 7, 1, 6, 8, 10, 2, 10, 8, 0, 1, 1] := by
  exact certifiedToList 11 34 Factor155.F [10, 8, 3, 6, 9, 1, 6, 6, 3, 10, 8, 8, 2, 2, 8, 7, 10, 4, 7, 6, 2, 5, 1, 3, 7, 1, 6, 8, 10, 2, 10, 8, 0, 1, 1] (by decide) (by decide) Factor155.certified
theorem product4 : factorsProduct 11 [[7, 1, 1], [8, 1, 6, 2, 1, 4, 5, 2, 4, 8, 1], [8, 0, 8, 9, 3, 10, 5, 3, 9, 3, 7, 4, 1, 10, 1], [4, 6, 5, 1, 8, 0, 8, 10, 5, 3, 10, 8, 3, 0, 7, 2, 1], [10, 8, 3, 6, 9, 1, 6, 6, 3, 10, 8, 8, 2, 2, 8, 7, 10, 4, 7, 6, 2, 5, 1, 3, 7, 1, 6, 8, 10, 2, 10, 8, 0, 1, 1]] = RowsP11.row76 := by
  decide

theorem order : Irreducible (pascal ℚ 76).charpoly := by
  apply certifyOrderOfFactors 76 (by decide) [(2, [[1, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 1, 1, 1, 1], [1, 1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1, 0, 1], [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1]]), (3, [[2, 1, 2, 2, 1], [1, 0, 2, 0, 1, 0, 0, 1, 2, 1], [1, 2, 2, 1, 1, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 0, 2, 0, 0, 1, 0, 1, 1, 1, 0, 1], [2, 1, 1, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 1, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 0, 1, 1, 1]]), (5, [[2, 0, 1], [3, 0, 1], [4, 0, 0, 3, 1], [4, 2, 4, 3, 1, 0, 4, 2, 2, 0, 2, 1, 0, 4, 3, 4, 4, 1], [1, 2, 3, 0, 0, 3, 3, 1, 1, 3, 0, 0, 1, 3, 3, 2, 0, 0, 0, 2, 1, 0, 2, 2, 1, 0, 0, 1, 1, 0, 4, 0, 3, 4, 0, 2, 4, 0, 3, 3, 0, 2, 3, 0, 3, 3, 4, 1, 3, 0, 2, 1]]), (11, [[7, 1, 1], [8, 1, 6, 2, 1, 4, 5, 2, 4, 8, 1], [8, 0, 8, 9, 3, 10, 5, 3, 9, 3, 7, 4, 1, 10, 1], [4, 6, 5, 1, 8, 0, 8, 10, 5, 3, 10, 8, 3, 0, 7, 2, 1], [10, 8, 3, 6, 9, 1, 6, 6, 3, 10, 8, 8, 2, 2, 8, 7, 10, 4, 7, 6, 2, 5, 1, 3, 7, 1, 6, 8, 10, 2, 10, 8, 0, 1, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 76 2 _ _ RowsP2.rowChecked76 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
      · exact factor1_6
      · exact factor1_7
      · exact factor1_8
    · refine ⟨by norm_num, ?_, certifyReduction 76 3 _ _ RowsP3.rowChecked76 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
    · refine ⟨by norm_num, ?_, certifyReduction 76 5 _ _ RowsP5.rowChecked76 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
      · exact factor3_5
    · refine ⟨by norm_num, ?_, certifyReduction 76 11 _ _ RowsP11.rowChecked76 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
      · exact factor4_4
      · exact factor4_5
  · decide

end ShiftedPascal.Order76
