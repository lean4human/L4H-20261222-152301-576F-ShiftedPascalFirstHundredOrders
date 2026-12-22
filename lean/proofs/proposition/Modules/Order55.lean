import RepairP17Order55Line53
import RepairP17Order55Line57
import Factors24
import Factors25
import PackedAssembly
import RowsP17
import RowsP2
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order55

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]).natDegree = deg [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1] := by
  exact certifiedToList 2 18 Factor71.F [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1] (by decide) (by decide) Factor71.certified
theorem factor1_3 : (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]).natDegree = deg [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] := by
  exact certifiedToList 2 36 Factor72.F [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] (by decide) (by decide) Factor72.certified
theorem product1 : factorsProduct 2 [[1, 1], [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1], [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]] = RowsP2.row55 := by
  decide

theorem factor2_1 : (asPoly 5 [4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 1]) ∧ (asPoly 5 [4, 1]).natDegree = deg [4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 1] (by decide)
theorem factor2_2 : (asPoly 5 [1, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 1]) ∧ (asPoly 5 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 1] (by decide)
theorem factor2_3 : (asPoly 5 [2, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 1]) ∧ (asPoly 5 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 1] (by decide)
theorem factor2_4 : (asPoly 5 [4, 4, 0, 2, 3, 0, 1, 0, 4, 2, 2, 2, 4, 1, 1, 0, 2, 0, 1, 3, 0, 4, 1, 1, 3, 0, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 1, 2, 0, 4, 0, 3, 4, 0, 4, 4, 3, 1, 3, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 4, 0, 2, 3, 0, 1, 0, 4, 2, 2, 2, 4, 1, 1, 0, 2, 0, 1, 3, 0, 4, 1, 1, 3, 0, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 1, 2, 0, 4, 0, 3, 4, 0, 4, 4, 3, 1, 3, 0, 1]) ∧ (asPoly 5 [4, 4, 0, 2, 3, 0, 1, 0, 4, 2, 2, 2, 4, 1, 1, 0, 2, 0, 1, 3, 0, 4, 1, 1, 3, 0, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 1, 2, 0, 4, 0, 3, 4, 0, 4, 4, 3, 1, 3, 0, 1]).natDegree = deg [4, 4, 0, 2, 3, 0, 1, 0, 4, 2, 2, 2, 4, 1, 1, 0, 2, 0, 1, 3, 0, 4, 1, 1, 3, 0, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 1, 2, 0, 4, 0, 3, 4, 0, 4, 4, 3, 1, 3, 0, 1] := by
  exact certifiedToList 5 50 Factor73.F [4, 4, 0, 2, 3, 0, 1, 0, 4, 2, 2, 2, 4, 1, 1, 0, 2, 0, 1, 3, 0, 4, 1, 1, 3, 0, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 1, 2, 0, 4, 0, 3, 4, 0, 4, 4, 3, 1, 3, 0, 1] (by decide) (by decide) Factor73.certified
theorem product2 : factorsProduct 5 [[4, 1], [1, 1], [1, 1], [2, 1], [2, 1], [4, 4, 0, 2, 3, 0, 1, 0, 4, 2, 2, 2, 4, 1, 1, 0, 2, 0, 1, 3, 0, 4, 1, 1, 3, 0, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 1, 2, 0, 4, 0, 3, 4, 0, 4, 4, 3, 1, 3, 0, 1]] = RowsP5.row55 := by
  decide

theorem factor3_1 : (asPoly 17 [1, 7, 1]).Monic ∧
    Irreducible (asPoly 17 [1, 7, 1]) ∧ (asPoly 17 [1, 7, 1]).natDegree = deg [1, 7, 1] := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact checkFactor_sound 17 [1, 7, 1] (by decide)
theorem factor3_2 : (asPoly 17 [1, 0, 3, 8, 6, 1]).Monic ∧
    Irreducible (asPoly 17 [1, 0, 3, 8, 6, 1]) ∧ (asPoly 17 [1, 0, 3, 8, 6, 1]).natDegree = deg [1, 0, 3, 8, 6, 1] := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact checkFactor_sound 17 [1, 0, 3, 8, 6, 1] (by decide)
theorem factor3_3 : (asPoly 17 [16, 10, 11, 8, 0, 10, 6, 7, 7, 9, 8, 1]).Monic ∧
    Irreducible (asPoly 17 [16, 10, 11, 8, 0, 10, 6, 7, 7, 9, 8, 1]) ∧ (asPoly 17 [16, 10, 11, 8, 0, 10, 6, 7, 7, 9, 8, 1]).natDegree = deg [16, 10, 11, 8, 0, 10, 6, 7, 7, 9, 8, 1] := by

  exact certifiedToList 17 11 RepairP17Order55Line53.F [16, 10, 11, 8, 0, 10, 6, 7, 7, 9, 8, 1] (by decide) (by decide) RepairP17Order55Line53.certified
theorem factor3_4 : (asPoly 17 [12, 11, 9, 8, 9, 1, 9, 9, 13, 10, 10, 15, 8, 4, 1]).Monic ∧
    Irreducible (asPoly 17 [12, 11, 9, 8, 9, 1, 9, 9, 13, 10, 10, 15, 8, 4, 1]) ∧ (asPoly 17 [12, 11, 9, 8, 9, 1, 9, 9, 13, 10, 10, 15, 8, 4, 1]).natDegree = deg [12, 11, 9, 8, 9, 1, 9, 9, 13, 10, 10, 15, 8, 4, 1] := by

  exact certifiedToList 17 14 RepairP17Order55Line57.F [12, 11, 9, 8, 9, 1, 9, 9, 13, 10, 10, 15, 8, 4, 1] (by decide) (by decide) RepairP17Order55Line57.certified
theorem factor3_5 : (asPoly 17 [10, 6, 16, 3, 2, 6, 11, 16, 2, 0, 13, 12, 2, 13, 1, 5, 1, 5, 2, 11, 11, 15, 16, 1]).Monic ∧
    Irreducible (asPoly 17 [10, 6, 16, 3, 2, 6, 11, 16, 2, 0, 13, 12, 2, 13, 1, 5, 1, 5, 2, 11, 11, 15, 16, 1]) ∧ (asPoly 17 [10, 6, 16, 3, 2, 6, 11, 16, 2, 0, 13, 12, 2, 13, 1, 5, 1, 5, 2, 11, 11, 15, 16, 1]).natDegree = deg [10, 6, 16, 3, 2, 6, 11, 16, 2, 0, 13, 12, 2, 13, 1, 5, 1, 5, 2, 11, 11, 15, 16, 1] := by
  exact certifiedToList 17 23 Factor74.F [10, 6, 16, 3, 2, 6, 11, 16, 2, 0, 13, 12, 2, 13, 1, 5, 1, 5, 2, 11, 11, 15, 16, 1] (by decide) (by decide) Factor74.certified
theorem product3 : factorsProduct 17 [[1, 7, 1], [1, 0, 3, 8, 6, 1], [16, 10, 11, 8, 0, 10, 6, 7, 7, 9, 8, 1], [12, 11, 9, 8, 9, 1, 9, 9, 13, 10, 10, 15, 8, 4, 1], [10, 6, 16, 3, 2, 6, 11, 16, 2, 0, 13, 12, 2, 13, 1, 5, 1, 5, 2, 11, 11, 15, 16, 1]] = RowsP17.row55 := by
  decide

theorem order : Irreducible (pascal ℚ 55).charpoly := by
  apply certifyOrderOfFactors 55 (by decide) [(2, [[1, 1], [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1], [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]]), (5, [[4, 1], [1, 1], [1, 1], [2, 1], [2, 1], [4, 4, 0, 2, 3, 0, 1, 0, 4, 2, 2, 2, 4, 1, 1, 0, 2, 0, 1, 3, 0, 4, 1, 1, 3, 0, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 1, 2, 0, 4, 0, 3, 4, 0, 4, 4, 3, 1, 3, 0, 1]]), (17, [[1, 7, 1], [1, 0, 3, 8, 6, 1], [16, 10, 11, 8, 0, 10, 6, 7, 7, 9, 8, 1], [12, 11, 9, 8, 9, 1, 9, 9, 13, 10, 10, 15, 8, 4, 1], [10, 6, 16, 3, 2, 6, 11, 16, 2, 0, 13, 12, 2, 13, 1, 5, 1, 5, 2, 11, 11, 15, 16, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 55 2 _ _ RowsP2.rowChecked55 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
    · refine ⟨by norm_num, ?_, certifyReduction 55 5 _ _ RowsP5.rowChecked55 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_2
      · exact factor2_3
      · exact factor2_3
      · exact factor2_4
    · refine ⟨by norm_num, ?_, certifyReduction 55 17 _ _ RowsP17.rowChecked55 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
      · exact factor3_5
  · decide

end ShiftedPascal.Order55
