import Factors57
import Factors58
import Factors59
import PackedAssembly
import RowsP11
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order82

theorem factor1_1 : (asPoly 3 [1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 1]) ∧ (asPoly 3 [1, 0, 1]).natDegree = deg [1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 1] (by decide)
theorem factor1_2 : (asPoly 3 [2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1]) ∧ (asPoly 3 [2, 2, 1]).natDegree = deg [2, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 1] (by decide)
theorem factor1_3 : (asPoly 3 [2, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 1, 1]) ∧ (asPoly 3 [2, 0, 1, 1]).natDegree = deg [2, 0, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 3 [1, 1, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 2, 1]) ∧ (asPoly 3 [1, 1, 2, 1]).natDegree = deg [1, 1, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 2, 1] (by decide)
theorem factor1_5 : (asPoly 3 [1, 0, 0, 0, 2, 2, 0, 1, 2, 1, 2, 2, 2, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 0, 0, 2, 2, 0, 1, 2, 1, 2, 2, 2, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 1]) ∧ (asPoly 3 [1, 0, 0, 0, 2, 2, 0, 1, 2, 1, 2, 2, 2, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 1]).natDegree = deg [1, 0, 0, 0, 2, 2, 0, 1, 2, 1, 2, 2, 2, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 1] := by
  exact certifiedToList 3 36 Factor171.F [1, 0, 0, 0, 2, 2, 0, 1, 2, 1, 2, 2, 2, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 1] (by decide) (by decide) Factor171.certified
theorem factor1_6 : (asPoly 3 [1, 1, 0, 2, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 0, 2, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 0, 0, 1]) ∧ (asPoly 3 [1, 1, 0, 2, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 0, 0, 1]).natDegree = deg [1, 1, 0, 2, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 0, 0, 1] := by
  exact certifiedToList 3 36 Factor172.F [1, 1, 0, 2, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 0, 0, 1] (by decide) (by decide) Factor172.certified
theorem product1 : factorsProduct 3 [[1, 0, 1], [2, 2, 1], [2, 0, 1, 1], [1, 1, 2, 1], [1, 0, 0, 0, 2, 2, 0, 1, 2, 1, 2, 2, 2, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 1], [1, 1, 0, 2, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 0, 0, 1]] = RowsP3.row82 := by
  decide

theorem factor2_1 : (asPoly 5 [2, 2, 0, 3, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 2, 0, 3, 0, 0, 1]) ∧ (asPoly 5 [2, 2, 0, 3, 0, 0, 1]).natDegree = deg [2, 2, 0, 3, 0, 0, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 2, 0, 3, 0, 0, 1] (by decide)
theorem factor2_2 : (asPoly 5 [3, 3, 0, 3, 0, 0, 4, 2, 3, 2, 0, 3, 2, 2, 0, 4, 2, 2, 3, 3, 2, 0, 0, 1, 0, 2, 2, 3, 4, 0, 4, 4, 0, 0, 4, 4, 3, 2, 4, 4, 0, 0, 4, 0, 3, 4, 1, 2, 0, 1, 1, 2, 1, 4, 2, 3, 4, 4, 4, 3, 4, 4, 1, 1, 1, 1, 3, 1, 2, 3, 0, 4, 0, 2, 1, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 3, 0, 3, 0, 0, 4, 2, 3, 2, 0, 3, 2, 2, 0, 4, 2, 2, 3, 3, 2, 0, 0, 1, 0, 2, 2, 3, 4, 0, 4, 4, 0, 0, 4, 4, 3, 2, 4, 4, 0, 0, 4, 0, 3, 4, 1, 2, 0, 1, 1, 2, 1, 4, 2, 3, 4, 4, 4, 3, 4, 4, 1, 1, 1, 1, 3, 1, 2, 3, 0, 4, 0, 2, 1, 2, 1]) ∧ (asPoly 5 [3, 3, 0, 3, 0, 0, 4, 2, 3, 2, 0, 3, 2, 2, 0, 4, 2, 2, 3, 3, 2, 0, 0, 1, 0, 2, 2, 3, 4, 0, 4, 4, 0, 0, 4, 4, 3, 2, 4, 4, 0, 0, 4, 0, 3, 4, 1, 2, 0, 1, 1, 2, 1, 4, 2, 3, 4, 4, 4, 3, 4, 4, 1, 1, 1, 1, 3, 1, 2, 3, 0, 4, 0, 2, 1, 2, 1]).natDegree = deg [3, 3, 0, 3, 0, 0, 4, 2, 3, 2, 0, 3, 2, 2, 0, 4, 2, 2, 3, 3, 2, 0, 0, 1, 0, 2, 2, 3, 4, 0, 4, 4, 0, 0, 4, 4, 3, 2, 4, 4, 0, 0, 4, 0, 3, 4, 1, 2, 0, 1, 1, 2, 1, 4, 2, 3, 4, 4, 4, 3, 4, 4, 1, 1, 1, 1, 3, 1, 2, 3, 0, 4, 0, 2, 1, 2, 1] := by
  exact certifiedToList 5 76 Factor173.F [3, 3, 0, 3, 0, 0, 4, 2, 3, 2, 0, 3, 2, 2, 0, 4, 2, 2, 3, 3, 2, 0, 0, 1, 0, 2, 2, 3, 4, 0, 4, 4, 0, 0, 4, 4, 3, 2, 4, 4, 0, 0, 4, 0, 3, 4, 1, 2, 0, 1, 1, 2, 1, 4, 2, 3, 4, 4, 4, 3, 4, 4, 1, 1, 1, 1, 3, 1, 2, 3, 0, 4, 0, 2, 1, 2, 1] (by decide) (by decide) Factor173.certified
theorem product2 : factorsProduct 5 [[2, 2, 0, 3, 0, 0, 1], [3, 3, 0, 3, 0, 0, 4, 2, 3, 2, 0, 3, 2, 2, 0, 4, 2, 2, 3, 3, 2, 0, 0, 1, 0, 2, 2, 3, 4, 0, 4, 4, 0, 0, 4, 4, 3, 2, 4, 4, 0, 0, 4, 0, 3, 4, 1, 2, 0, 1, 1, 2, 1, 4, 2, 3, 4, 4, 4, 3, 4, 4, 1, 1, 1, 1, 3, 1, 2, 3, 0, 4, 0, 2, 1, 2, 1]] = RowsP5.row82 := by
  decide

theorem factor3_1 : (asPoly 11 [4, 4, 7, 7, 0, 1]).Monic ∧
    Irreducible (asPoly 11 [4, 4, 7, 7, 0, 1]) ∧ (asPoly 11 [4, 4, 7, 7, 0, 1]).natDegree = deg [4, 4, 7, 7, 0, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [4, 4, 7, 7, 0, 1] (by decide)
theorem factor3_2 : (asPoly 11 [2, 5, 5, 9, 6, 7, 10, 5, 6, 0, 1]).Monic ∧
    Irreducible (asPoly 11 [2, 5, 5, 9, 6, 7, 10, 5, 6, 0, 1]) ∧ (asPoly 11 [2, 5, 5, 9, 6, 7, 10, 5, 6, 0, 1]).natDegree = deg [2, 5, 5, 9, 6, 7, 10, 5, 6, 0, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [2, 5, 5, 9, 6, 7, 10, 5, 6, 0, 1] (by decide)
theorem factor3_3 : (asPoly 11 [6, 6, 7, 5, 1, 8, 4, 2, 7, 3, 5, 4, 9, 7, 9, 1]).Monic ∧
    Irreducible (asPoly 11 [6, 6, 7, 5, 1, 8, 4, 2, 7, 3, 5, 4, 9, 7, 9, 1]) ∧ (asPoly 11 [6, 6, 7, 5, 1, 8, 4, 2, 7, 3, 5, 4, 9, 7, 9, 1]).natDegree = deg [6, 6, 7, 5, 1, 8, 4, 2, 7, 3, 5, 4, 9, 7, 9, 1] := by
  exact certifiedToList 11 15 Factor174.F [6, 6, 7, 5, 1, 8, 4, 2, 7, 3, 5, 4, 9, 7, 9, 1] (by decide) (by decide) Factor174.certified
theorem factor3_4 : (asPoly 11 [4, 10, 2, 4, 7, 6, 3, 2, 5, 2, 9, 1, 8, 0, 3, 5, 9, 3, 5, 3, 4, 0, 1]).Monic ∧
    Irreducible (asPoly 11 [4, 10, 2, 4, 7, 6, 3, 2, 5, 2, 9, 1, 8, 0, 3, 5, 9, 3, 5, 3, 4, 0, 1]) ∧ (asPoly 11 [4, 10, 2, 4, 7, 6, 3, 2, 5, 2, 9, 1, 8, 0, 3, 5, 9, 3, 5, 3, 4, 0, 1]).natDegree = deg [4, 10, 2, 4, 7, 6, 3, 2, 5, 2, 9, 1, 8, 0, 3, 5, 9, 3, 5, 3, 4, 0, 1] := by
  exact certifiedToList 11 22 Factor175.F [4, 10, 2, 4, 7, 6, 3, 2, 5, 2, 9, 1, 8, 0, 3, 5, 9, 3, 5, 3, 4, 0, 1] (by decide) (by decide) Factor175.certified
theorem factor3_5 : (asPoly 11 [9, 9, 7, 6, 6, 5, 2, 1, 0, 6, 5, 10, 5, 1, 6, 5, 3, 8, 6, 9, 10, 10, 9, 9, 5, 2, 2, 9, 4, 9, 1]).Monic ∧
    Irreducible (asPoly 11 [9, 9, 7, 6, 6, 5, 2, 1, 0, 6, 5, 10, 5, 1, 6, 5, 3, 8, 6, 9, 10, 10, 9, 9, 5, 2, 2, 9, 4, 9, 1]) ∧ (asPoly 11 [9, 9, 7, 6, 6, 5, 2, 1, 0, 6, 5, 10, 5, 1, 6, 5, 3, 8, 6, 9, 10, 10, 9, 9, 5, 2, 2, 9, 4, 9, 1]).natDegree = deg [9, 9, 7, 6, 6, 5, 2, 1, 0, 6, 5, 10, 5, 1, 6, 5, 3, 8, 6, 9, 10, 10, 9, 9, 5, 2, 2, 9, 4, 9, 1] := by
  exact certifiedToList 11 30 Factor176.F [9, 9, 7, 6, 6, 5, 2, 1, 0, 6, 5, 10, 5, 1, 6, 5, 3, 8, 6, 9, 10, 10, 9, 9, 5, 2, 2, 9, 4, 9, 1] (by decide) (by decide) Factor176.certified
theorem product3 : factorsProduct 11 [[4, 4, 7, 7, 0, 1], [2, 5, 5, 9, 6, 7, 10, 5, 6, 0, 1], [6, 6, 7, 5, 1, 8, 4, 2, 7, 3, 5, 4, 9, 7, 9, 1], [4, 10, 2, 4, 7, 6, 3, 2, 5, 2, 9, 1, 8, 0, 3, 5, 9, 3, 5, 3, 4, 0, 1], [9, 9, 7, 6, 6, 5, 2, 1, 0, 6, 5, 10, 5, 1, 6, 5, 3, 8, 6, 9, 10, 10, 9, 9, 5, 2, 2, 9, 4, 9, 1]] = RowsP11.row82 := by
  decide

theorem order : Irreducible (pascal ℚ 82).charpoly := by
  apply certifyOrderOfFactors 82 (by decide) [(3, [[1, 0, 1], [2, 2, 1], [2, 0, 1, 1], [1, 1, 2, 1], [1, 0, 0, 0, 2, 2, 0, 1, 2, 1, 2, 2, 2, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 1], [1, 1, 0, 2, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 0, 0, 1]]), (5, [[2, 2, 0, 3, 0, 0, 1], [3, 3, 0, 3, 0, 0, 4, 2, 3, 2, 0, 3, 2, 2, 0, 4, 2, 2, 3, 3, 2, 0, 0, 1, 0, 2, 2, 3, 4, 0, 4, 4, 0, 0, 4, 4, 3, 2, 4, 4, 0, 0, 4, 0, 3, 4, 1, 2, 0, 1, 1, 2, 1, 4, 2, 3, 4, 4, 4, 3, 4, 4, 1, 1, 1, 1, 3, 1, 2, 3, 0, 4, 0, 2, 1, 2, 1]]), (11, [[4, 4, 7, 7, 0, 1], [2, 5, 5, 9, 6, 7, 10, 5, 6, 0, 1], [6, 6, 7, 5, 1, 8, 4, 2, 7, 3, 5, 4, 9, 7, 9, 1], [4, 10, 2, 4, 7, 6, 3, 2, 5, 2, 9, 1, 8, 0, 3, 5, 9, 3, 5, 3, 4, 0, 1], [9, 9, 7, 6, 6, 5, 2, 1, 0, 6, 5, 10, 5, 1, 6, 5, 3, 8, 6, 9, 10, 10, 9, 9, 5, 2, 2, 9, 4, 9, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 82 3 _ _ RowsP3.rowChecked82 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
      · exact factor1_6
    · refine ⟨by norm_num, ?_, certifyReduction 82 5 _ _ RowsP5.rowChecked82 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
    · refine ⟨by norm_num, ?_, certifyReduction 82 11 _ _ RowsP11.rowChecked82 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
      · exact factor3_5
  · decide

end ShiftedPascal.Order82
