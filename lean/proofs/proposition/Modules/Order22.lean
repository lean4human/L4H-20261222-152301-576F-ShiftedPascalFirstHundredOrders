import RepairP13Order22Line102
import Factors1
import PackedAssembly
import RowsP11
import RowsP13
import RowsP2
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order22

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1]) ∧ (asPoly 2 [1, 1, 1]).natDegree = deg [1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1]).natDegree = deg [1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 1]).natDegree = deg [1, 1, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 0, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1]).natDegree = deg [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1] (by decide)
theorem product1 : factorsProduct 2 [[1, 1], [1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1]] = RowsP2.row22 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1]) ∧ (asPoly 3 [2, 1, 1]).natDegree = deg [2, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 2, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1, 0, 1, 1]) ∧ (asPoly 3 [2, 2, 1, 0, 1, 1]).natDegree = deg [2, 2, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 1, 0, 1, 1] (by decide)
theorem factor2_3 : (asPoly 3 [1, 2, 0, 2, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 0, 2, 1, 1, 0, 1]) ∧ (asPoly 3 [1, 2, 0, 2, 1, 1, 0, 1]).natDegree = deg [1, 2, 0, 2, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 0, 2, 1, 1, 0, 1] (by decide)
theorem factor2_4 : (asPoly 3 [1, 1, 2, 2, 0, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 2, 2, 0, 0, 0, 0, 1]) ∧ (asPoly 3 [1, 1, 2, 2, 0, 0, 0, 0, 1]).natDegree = deg [1, 1, 2, 2, 0, 0, 0, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 2, 2, 0, 0, 0, 0, 1] (by decide)
theorem product2 : factorsProduct 3 [[2, 1, 1], [2, 2, 1, 0, 1, 1], [1, 2, 0, 2, 1, 1, 0, 1], [1, 1, 2, 2, 0, 0, 0, 0, 1]] = RowsP3.row22 := by
  decide

theorem factor3_1 : (asPoly 5 [2, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 1]) ∧ (asPoly 5 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 1] (by decide)
theorem factor3_2 : (asPoly 5 [1, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 4, 1]) ∧ (asPoly 5 [1, 4, 1]).natDegree = deg [1, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 4, 1] (by decide)
theorem factor3_3 : (asPoly 5 [2, 0, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 0, 3, 1]) ∧ (asPoly 5 [2, 0, 3, 1]).natDegree = deg [2, 0, 3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 0, 3, 1] (by decide)
theorem factor3_4 : (asPoly 5 [4, 0, 1, 2, 2, 4, 1, 0, 0, 4, 2, 1, 4, 0, 2, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 0, 1, 2, 2, 4, 1, 0, 0, 4, 2, 1, 4, 0, 2, 3, 1]) ∧ (asPoly 5 [4, 0, 1, 2, 2, 4, 1, 0, 0, 4, 2, 1, 4, 0, 2, 3, 1]).natDegree = deg [4, 0, 1, 2, 2, 4, 1, 0, 0, 4, 2, 1, 4, 0, 2, 3, 1] := by
  exact certifiedToList 5 16 Factor2.F [4, 0, 1, 2, 2, 4, 1, 0, 0, 4, 2, 1, 4, 0, 2, 3, 1] (by decide) (by decide) Factor2.certified
theorem product3 : factorsProduct 5 [[2, 1], [1, 4, 1], [2, 0, 3, 1], [4, 0, 1, 2, 2, 4, 1, 0, 0, 4, 2, 1, 4, 0, 2, 3, 1]] = RowsP5.row22 := by
  decide

theorem factor4_1 : (asPoly 11 [8, 1]).Monic ∧
    Irreducible (asPoly 11 [8, 1]) ∧ (asPoly 11 [8, 1]).natDegree = deg [8, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [8, 1] (by decide)
theorem factor4_2 : (asPoly 11 [10, 1]).Monic ∧
    Irreducible (asPoly 11 [10, 1]) ∧ (asPoly 11 [10, 1]).natDegree = deg [10, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [10, 1] (by decide)
theorem factor4_3 : (asPoly 11 [8, 4, 2, 9, 9, 10, 8, 3, 6, 1]).Monic ∧
    Irreducible (asPoly 11 [8, 4, 2, 9, 9, 10, 8, 3, 6, 1]) ∧ (asPoly 11 [8, 4, 2, 9, 9, 10, 8, 3, 6, 1]).natDegree = deg [8, 4, 2, 9, 9, 10, 8, 3, 6, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [8, 4, 2, 9, 9, 10, 8, 3, 6, 1] (by decide)
theorem factor4_4 : (asPoly 11 [6, 9, 3, 3, 0, 2, 9, 9, 5, 0, 9, 1]).Monic ∧
    Irreducible (asPoly 11 [6, 9, 3, 3, 0, 2, 9, 9, 5, 0, 9, 1]) ∧ (asPoly 11 [6, 9, 3, 3, 0, 2, 9, 9, 5, 0, 9, 1]).natDegree = deg [6, 9, 3, 3, 0, 2, 9, 9, 5, 0, 9, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [6, 9, 3, 3, 0, 2, 9, 9, 5, 0, 9, 1] (by decide)
theorem product4 : factorsProduct 11 [[8, 1], [10, 1], [8, 4, 2, 9, 9, 10, 8, 3, 6, 1], [6, 9, 3, 3, 0, 2, 9, 9, 5, 0, 9, 1]] = RowsP11.row22 := by
  decide

theorem factor5_1 : (asPoly 13 [3, 1]).Monic ∧
    Irreducible (asPoly 13 [3, 1]) ∧ (asPoly 13 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact checkFactor_sound 13 [3, 1] (by decide)
theorem factor5_2 : (asPoly 13 [7, 12, 6, 1, 11, 6, 8, 0, 4, 1]).Monic ∧
    Irreducible (asPoly 13 [7, 12, 6, 1, 11, 6, 8, 0, 4, 1]) ∧ (asPoly 13 [7, 12, 6, 1, 11, 6, 8, 0, 4, 1]).natDegree = deg [7, 12, 6, 1, 11, 6, 8, 0, 4, 1] := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact checkFactor_sound 13 [7, 12, 6, 1, 11, 6, 8, 0, 4, 1] (by decide)
theorem factor5_3 : (asPoly 13 [5, 11, 4, 12, 1, 1, 1, 5, 7, 9, 10, 0, 1]).Monic ∧
    Irreducible (asPoly 13 [5, 11, 4, 12, 1, 1, 1, 5, 7, 9, 10, 0, 1]) ∧ (asPoly 13 [5, 11, 4, 12, 1, 1, 1, 5, 7, 9, 10, 0, 1]).natDegree = deg [5, 11, 4, 12, 1, 1, 1, 5, 7, 9, 10, 0, 1] := by

  exact certifiedToList 13 12 RepairP13Order22Line102.F [5, 11, 4, 12, 1, 1, 1, 5, 7, 9, 10, 0, 1] (by decide) (by decide) RepairP13Order22Line102.certified
theorem product5 : factorsProduct 13 [[3, 1], [7, 12, 6, 1, 11, 6, 8, 0, 4, 1], [5, 11, 4, 12, 1, 1, 1, 5, 7, 9, 10, 0, 1]] = RowsP13.row22 := by
  decide

theorem order : Irreducible (pascal ℚ 22).charpoly := by
  apply certifyOrderOfFactors 22 (by decide) [(2, [[1, 1], [1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1]]), (3, [[2, 1, 1], [2, 2, 1, 0, 1, 1], [1, 2, 0, 2, 1, 1, 0, 1], [1, 1, 2, 2, 0, 0, 0, 0, 1]]), (5, [[2, 1], [1, 4, 1], [2, 0, 3, 1], [4, 0, 1, 2, 2, 4, 1, 0, 0, 4, 2, 1, 4, 0, 2, 3, 1]]), (11, [[8, 1], [10, 1], [8, 4, 2, 9, 9, 10, 8, 3, 6, 1], [6, 9, 3, 3, 0, 2, 9, 9, 5, 0, 9, 1]]), (13, [[3, 1], [7, 12, 6, 1, 11, 6, 8, 0, 4, 1], [5, 11, 4, 12, 1, 1, 1, 5, 7, 9, 10, 0, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 22 2 _ _ RowsP2.rowChecked22 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
    · refine ⟨by norm_num, ?_, certifyReduction 22 3 _ _ RowsP3.rowChecked22 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
    · refine ⟨by norm_num, ?_, certifyReduction 22 5 _ _ RowsP5.rowChecked22 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
    · refine ⟨by norm_num, ?_, certifyReduction 22 11 _ _ RowsP11.rowChecked22 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
      · exact factor4_4
    · refine ⟨by norm_num, ?_, certifyReduction 22 13 _ _ RowsP13.rowChecked22 product5⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor5_1
      · exact factor5_2
      · exact factor5_3
  · decide

end ShiftedPascal.Order22
