import Factors3
import PackedAssembly
import RowsP11
import RowsP2
import RowsP5
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order27

theorem factor1_1 : (asPoly 2 [1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1]) ∧ (asPoly 2 [1, 1, 1]).natDegree = deg [1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 1]).natDegree = deg [1, 1, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1]).natDegree = deg [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1] := by
  exact certifiedToList 2 20 Factor7.F [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1] (by decide) (by decide) Factor7.certified
theorem product1 : factorsProduct 2 [[1, 1, 1], [1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1]] = RowsP2.row27 := by
  decide

theorem factor2_1 : (asPoly 5 [1, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 1]) ∧ (asPoly 5 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 1] (by decide)
theorem factor2_2 : (asPoly 5 [2, 1, 3, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 1, 3, 4, 1]) ∧ (asPoly 5 [2, 1, 3, 4, 1]).natDegree = deg [2, 1, 3, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 1, 3, 4, 1] (by decide)
theorem factor2_3 : (asPoly 5 [1, 1, 2, 0, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 1, 2, 0, 2, 1, 1]) ∧ (asPoly 5 [1, 1, 2, 0, 2, 1, 1]).natDegree = deg [1, 1, 2, 0, 2, 1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 1, 2, 0, 2, 1, 1] (by decide)
theorem factor2_4 : (asPoly 5 [2, 1, 1, 3, 2, 3, 2, 2, 3, 1, 1, 3, 3, 4, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 1, 1, 3, 2, 3, 2, 2, 3, 1, 1, 3, 3, 4, 1, 1, 1]) ∧ (asPoly 5 [2, 1, 1, 3, 2, 3, 2, 2, 3, 1, 1, 3, 3, 4, 1, 1, 1]).natDegree = deg [2, 1, 1, 3, 2, 3, 2, 2, 3, 1, 1, 3, 3, 4, 1, 1, 1] := by
  exact certifiedToList 5 16 Factor8.F [2, 1, 1, 3, 2, 3, 2, 2, 3, 1, 1, 3, 3, 4, 1, 1, 1] (by decide) (by decide) Factor8.certified
theorem product2 : factorsProduct 5 [[1, 1], [2, 1, 3, 4, 1], [1, 1, 2, 0, 2, 1, 1], [2, 1, 1, 3, 2, 3, 2, 2, 3, 1, 1, 3, 3, 4, 1, 1, 1]] = RowsP5.row27 := by
  decide

theorem factor3_1 : (asPoly 7 [6, 4, 0, 1]).Monic ∧
    Irreducible (asPoly 7 [6, 4, 0, 1]) ∧ (asPoly 7 [6, 4, 0, 1]).natDegree = deg [6, 4, 0, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [6, 4, 0, 1] (by decide)
theorem factor3_2 : (asPoly 7 [5, 3, 6, 0, 1]).Monic ∧
    Irreducible (asPoly 7 [5, 3, 6, 0, 1]) ∧ (asPoly 7 [5, 3, 6, 0, 1]).natDegree = deg [5, 3, 6, 0, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [5, 3, 6, 0, 1] (by decide)
theorem factor3_3 : (asPoly 7 [3, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 0, 0, 1, 1]) ∧ (asPoly 7 [3, 0, 0, 1, 1]).natDegree = deg [3, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [3, 0, 0, 1, 1] (by decide)
theorem factor3_4 : (asPoly 7 [1, 2, 0, 5, 3, 3, 2, 4, 1, 5, 0, 4, 5, 0, 5, 6, 1]).Monic ∧
    Irreducible (asPoly 7 [1, 2, 0, 5, 3, 3, 2, 4, 1, 5, 0, 4, 5, 0, 5, 6, 1]) ∧ (asPoly 7 [1, 2, 0, 5, 3, 3, 2, 4, 1, 5, 0, 4, 5, 0, 5, 6, 1]).natDegree = deg [1, 2, 0, 5, 3, 3, 2, 4, 1, 5, 0, 4, 5, 0, 5, 6, 1] := by
  exact certifiedToList 7 16 Factor9.F [1, 2, 0, 5, 3, 3, 2, 4, 1, 5, 0, 4, 5, 0, 5, 6, 1] (by decide) (by decide) Factor9.certified
theorem product3 : factorsProduct 7 [[6, 4, 0, 1], [5, 3, 6, 0, 1], [3, 0, 0, 1, 1], [1, 2, 0, 5, 3, 3, 2, 4, 1, 5, 0, 4, 5, 0, 5, 6, 1]] = RowsP7.row27 := by
  decide

theorem factor4_1 : (asPoly 11 [7, 4, 4, 9, 1]).Monic ∧
    Irreducible (asPoly 11 [7, 4, 4, 9, 1]) ∧ (asPoly 11 [7, 4, 4, 9, 1]).natDegree = deg [7, 4, 4, 9, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [7, 4, 4, 9, 1] (by decide)
theorem factor4_2 : (asPoly 11 [10, 7, 2, 5, 6, 0, 7, 1, 9, 6, 7, 1]).Monic ∧
    Irreducible (asPoly 11 [10, 7, 2, 5, 6, 0, 7, 1, 9, 6, 7, 1]) ∧ (asPoly 11 [10, 7, 2, 5, 6, 0, 7, 1, 9, 6, 7, 1]).natDegree = deg [10, 7, 2, 5, 6, 0, 7, 1, 9, 6, 7, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [10, 7, 2, 5, 6, 0, 7, 1, 9, 6, 7, 1] (by decide)
theorem factor4_3 : (asPoly 11 [8, 5, 3, 0, 0, 3, 7, 1, 8, 1, 4, 2, 1]).Monic ∧
    Irreducible (asPoly 11 [8, 5, 3, 0, 0, 3, 7, 1, 8, 1, 4, 2, 1]) ∧ (asPoly 11 [8, 5, 3, 0, 0, 3, 7, 1, 8, 1, 4, 2, 1]).natDegree = deg [8, 5, 3, 0, 0, 3, 7, 1, 8, 1, 4, 2, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [8, 5, 3, 0, 0, 3, 7, 1, 8, 1, 4, 2, 1] (by decide)
theorem product4 : factorsProduct 11 [[7, 4, 4, 9, 1], [10, 7, 2, 5, 6, 0, 7, 1, 9, 6, 7, 1], [8, 5, 3, 0, 0, 3, 7, 1, 8, 1, 4, 2, 1]] = RowsP11.row27 := by
  decide

theorem order : Irreducible (pascal ℚ 27).charpoly := by
  apply certifyOrderOfFactors 27 (by decide) [(2, [[1, 1, 1], [1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1]]), (5, [[1, 1], [2, 1, 3, 4, 1], [1, 1, 2, 0, 2, 1, 1], [2, 1, 1, 3, 2, 3, 2, 2, 3, 1, 1, 3, 3, 4, 1, 1, 1]]), (7, [[6, 4, 0, 1], [5, 3, 6, 0, 1], [3, 0, 0, 1, 1], [1, 2, 0, 5, 3, 3, 2, 4, 1, 5, 0, 4, 5, 0, 5, 6, 1]]), (11, [[7, 4, 4, 9, 1], [10, 7, 2, 5, 6, 0, 7, 1, 9, 6, 7, 1], [8, 5, 3, 0, 0, 3, 7, 1, 8, 1, 4, 2, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 27 2 _ _ RowsP2.rowChecked27 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
    · refine ⟨by norm_num, ?_, certifyReduction 27 5 _ _ RowsP5.rowChecked27 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
    · refine ⟨by norm_num, ?_, certifyReduction 27 7 _ _ RowsP7.rowChecked27 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
    · refine ⟨by norm_num, ?_, certifyReduction 27 11 _ _ RowsP11.rowChecked27 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
  · decide

end ShiftedPascal.Order27
