import Factors8
import Factors9
import PackedAssembly
import RowsP13
import RowsP2
import RowsP3
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order38

theorem factor1_1 : (asPoly 2 [1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 1]).natDegree = deg [1, 1, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1]).natDegree = deg [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1] := by
  exact certifiedToList 2 30 Factor24.F [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1] (by decide) (by decide) Factor24.certified
theorem product1 : factorsProduct 2 [[1, 1, 0, 1], [1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1]] = RowsP2.row38 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 0, 1]) ∧ (asPoly 3 [2, 2, 0, 1]).natDegree = deg [2, 2, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 0, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 2, 0, 1, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 0, 1, 0, 1, 1, 1]) ∧ (asPoly 3 [2, 2, 0, 1, 0, 1, 1, 1]).natDegree = deg [2, 2, 0, 1, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 0, 1, 0, 1, 1, 1] (by decide)
theorem factor2_3 : (asPoly 3 [2, 1, 1, 2, 2, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1, 2, 2, 1, 1, 1]) ∧ (asPoly 3 [2, 1, 1, 2, 2, 1, 1, 1]).natDegree = deg [2, 1, 1, 2, 2, 1, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 1, 2, 2, 1, 1, 1] (by decide)
theorem factor2_4 : (asPoly 3 [2, 0, 2, 1, 2, 2, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 2, 1, 2, 2, 2, 2, 1]) ∧ (asPoly 3 [2, 0, 2, 1, 2, 2, 2, 2, 1]).natDegree = deg [2, 0, 2, 1, 2, 2, 2, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 0, 2, 1, 2, 2, 2, 2, 1] (by decide)
theorem factor2_5 : (asPoly 3 [1, 2, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 2, 1]) ∧ (asPoly 3 [1, 2, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 2, 1]).natDegree = deg [1, 2, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 2, 1] (by decide)
theorem product2 : factorsProduct 3 [[2, 2, 0, 1], [2, 2, 0, 1, 0, 1, 1, 1], [2, 1, 1, 2, 2, 1, 1, 1], [2, 0, 2, 1, 2, 2, 2, 2, 1], [1, 2, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 2, 1]] = RowsP3.row38 := by
  decide

theorem factor3_1 : (asPoly 7 [3, 1, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 1, 1]) ∧ (asPoly 7 [3, 1, 1]).natDegree = deg [3, 1, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [3, 1, 1] (by decide)
theorem factor3_2 : (asPoly 7 [1, 4, 1]).Monic ∧
    Irreducible (asPoly 7 [1, 4, 1]) ∧ (asPoly 7 [1, 4, 1]).natDegree = deg [1, 4, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [1, 4, 1] (by decide)
theorem factor3_3 : (asPoly 7 [3, 1, 5, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 1, 5, 1]) ∧ (asPoly 7 [3, 1, 5, 1]).natDegree = deg [3, 1, 5, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [3, 1, 5, 1] (by decide)
theorem factor3_4 : (asPoly 7 [4, 2, 5, 4, 0, 5, 0, 5, 0, 3, 4, 0, 1, 6, 2, 6, 1, 6, 2, 6, 0, 0, 5, 6, 3, 4, 6, 6, 6, 0, 5, 1]).Monic ∧
    Irreducible (asPoly 7 [4, 2, 5, 4, 0, 5, 0, 5, 0, 3, 4, 0, 1, 6, 2, 6, 1, 6, 2, 6, 0, 0, 5, 6, 3, 4, 6, 6, 6, 0, 5, 1]) ∧ (asPoly 7 [4, 2, 5, 4, 0, 5, 0, 5, 0, 3, 4, 0, 1, 6, 2, 6, 1, 6, 2, 6, 0, 0, 5, 6, 3, 4, 6, 6, 6, 0, 5, 1]).natDegree = deg [4, 2, 5, 4, 0, 5, 0, 5, 0, 3, 4, 0, 1, 6, 2, 6, 1, 6, 2, 6, 0, 0, 5, 6, 3, 4, 6, 6, 6, 0, 5, 1] := by
  exact certifiedToList 7 31 Factor25.F [4, 2, 5, 4, 0, 5, 0, 5, 0, 3, 4, 0, 1, 6, 2, 6, 1, 6, 2, 6, 0, 0, 5, 6, 3, 4, 6, 6, 6, 0, 5, 1] (by decide) (by decide) Factor25.certified
theorem product3 : factorsProduct 7 [[3, 1, 1], [1, 4, 1], [3, 1, 5, 1], [4, 2, 5, 4, 0, 5, 0, 5, 0, 3, 4, 0, 1, 6, 2, 6, 1, 6, 2, 6, 0, 0, 5, 6, 3, 4, 6, 6, 6, 0, 5, 1]] = RowsP7.row38 := by
  decide

theorem factor4_1 : (asPoly 13 [3, 1]).Monic ∧
    Irreducible (asPoly 13 [3, 1]) ∧ (asPoly 13 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact checkFactor_sound 13 [3, 1] (by decide)
theorem factor4_2 : (asPoly 13 [6, 1]).Monic ∧
    Irreducible (asPoly 13 [6, 1]) ∧ (asPoly 13 [6, 1]).natDegree = deg [6, 1] := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact checkFactor_sound 13 [6, 1] (by decide)
theorem factor4_3 : (asPoly 13 [3, 1, 10, 4, 9, 1, 5, 5, 5, 6, 10, 4, 11, 6, 2, 6, 10, 1]).Monic ∧
    Irreducible (asPoly 13 [3, 1, 10, 4, 9, 1, 5, 5, 5, 6, 10, 4, 11, 6, 2, 6, 10, 1]) ∧ (asPoly 13 [3, 1, 10, 4, 9, 1, 5, 5, 5, 6, 10, 4, 11, 6, 2, 6, 10, 1]).natDegree = deg [3, 1, 10, 4, 9, 1, 5, 5, 5, 6, 10, 4, 11, 6, 2, 6, 10, 1] := by
  exact certifiedToList 13 17 Factor26.F [3, 1, 10, 4, 9, 1, 5, 5, 5, 6, 10, 4, 11, 6, 2, 6, 10, 1] (by decide) (by decide) Factor26.certified
theorem factor4_4 : (asPoly 13 [7, 10, 7, 2, 2, 2, 7, 9, 9, 11, 1, 2, 12, 3, 7, 0, 6, 0, 7, 1]).Monic ∧
    Irreducible (asPoly 13 [7, 10, 7, 2, 2, 2, 7, 9, 9, 11, 1, 2, 12, 3, 7, 0, 6, 0, 7, 1]) ∧ (asPoly 13 [7, 10, 7, 2, 2, 2, 7, 9, 9, 11, 1, 2, 12, 3, 7, 0, 6, 0, 7, 1]).natDegree = deg [7, 10, 7, 2, 2, 2, 7, 9, 9, 11, 1, 2, 12, 3, 7, 0, 6, 0, 7, 1] := by
  exact certifiedToList 13 19 Factor27.F [7, 10, 7, 2, 2, 2, 7, 9, 9, 11, 1, 2, 12, 3, 7, 0, 6, 0, 7, 1] (by decide) (by decide) Factor27.certified
theorem product4 : factorsProduct 13 [[3, 1], [6, 1], [3, 1, 10, 4, 9, 1, 5, 5, 5, 6, 10, 4, 11, 6, 2, 6, 10, 1], [7, 10, 7, 2, 2, 2, 7, 9, 9, 11, 1, 2, 12, 3, 7, 0, 6, 0, 7, 1]] = RowsP13.row38 := by
  decide

theorem order : Irreducible (pascal ℚ 38).charpoly := by
  apply certifyOrderOfFactors 38 (by decide) [(2, [[1, 1, 0, 1], [1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1]]), (3, [[2, 2, 0, 1], [2, 2, 0, 1, 0, 1, 1, 1], [2, 1, 1, 2, 2, 1, 1, 1], [2, 0, 2, 1, 2, 2, 2, 2, 1], [1, 2, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 2, 1]]), (7, [[3, 1, 1], [1, 4, 1], [3, 1, 5, 1], [4, 2, 5, 4, 0, 5, 0, 5, 0, 3, 4, 0, 1, 6, 2, 6, 1, 6, 2, 6, 0, 0, 5, 6, 3, 4, 6, 6, 6, 0, 5, 1]]), (13, [[3, 1], [6, 1], [3, 1, 10, 4, 9, 1, 5, 5, 5, 6, 10, 4, 11, 6, 2, 6, 10, 1], [7, 10, 7, 2, 2, 2, 7, 9, 9, 11, 1, 2, 12, 3, 7, 0, 6, 0, 7, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 38 2 _ _ RowsP2.rowChecked38 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
    · refine ⟨by norm_num, ?_, certifyReduction 38 3 _ _ RowsP3.rowChecked38 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
    · refine ⟨by norm_num, ?_, certifyReduction 38 7 _ _ RowsP7.rowChecked38 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
    · refine ⟨by norm_num, ?_, certifyReduction 38 13 _ _ RowsP13.rowChecked38 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
      · exact factor4_4
  · decide

end ShiftedPascal.Order38
