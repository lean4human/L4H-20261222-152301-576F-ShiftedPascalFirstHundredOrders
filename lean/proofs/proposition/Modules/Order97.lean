import Factors76
import PackedAssembly
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order97

theorem factor1_1 : (asPoly 3 [2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1]) ∧ (asPoly 3 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1] (by decide)
theorem factor1_2 : (asPoly 3 [2, 2, 0, 2, 0, 2, 1, 0, 2, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 0, 2, 0, 2, 1, 0, 2, 1, 1, 1]) ∧ (asPoly 3 [2, 2, 0, 2, 0, 2, 1, 0, 2, 1, 1, 1]).natDegree = deg [2, 2, 0, 2, 0, 2, 1, 0, 2, 1, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 0, 2, 0, 2, 1, 0, 2, 1, 1, 1] (by decide)
theorem factor1_3 : (asPoly 3 [2, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 2, 1]) ∧ (asPoly 3 [2, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 2, 1]).natDegree = deg [2, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 2, 1] := by
  exact certifiedToList 3 20 Factor226.F [2, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 2, 1] (by decide) (by decide) Factor226.certified
theorem factor1_4 : (asPoly 3 [1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 2, 1, 0, 1, 1, 2, 1, 1, 2, 2, 0, 2, 0, 1, 2, 0, 0, 1, 2, 2, 2, 1, 0, 1, 1, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 2, 1, 0, 1, 1, 2, 1, 1, 2, 2, 0, 2, 0, 1, 2, 0, 0, 1, 2, 2, 2, 1, 0, 1, 1, 2, 0, 1]) ∧ (asPoly 3 [1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 2, 1, 0, 1, 1, 2, 1, 1, 2, 2, 0, 2, 0, 1, 2, 0, 0, 1, 2, 2, 2, 1, 0, 1, 1, 2, 0, 1]).natDegree = deg [1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 2, 1, 0, 1, 1, 2, 1, 1, 2, 2, 0, 2, 0, 1, 2, 0, 0, 1, 2, 2, 2, 1, 0, 1, 1, 2, 0, 1] := by
  exact certifiedToList 3 65 Factor227.F [1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 2, 1, 0, 1, 1, 2, 1, 1, 2, 2, 0, 2, 0, 1, 2, 0, 0, 1, 2, 2, 2, 1, 0, 1, 1, 2, 0, 1] (by decide) (by decide) Factor227.certified
theorem product1 : factorsProduct 3 [[2, 1], [2, 2, 0, 2, 0, 2, 1, 0, 2, 1, 1, 1], [2, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 2, 1], [1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 2, 1, 0, 1, 1, 2, 1, 1, 2, 2, 0, 2, 0, 1, 2, 0, 0, 1, 2, 2, 2, 1, 0, 1, 1, 2, 0, 1]] = RowsP3.row97 := by
  decide

theorem factor2_1 : (asPoly 5 [3, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 2, 1]) ∧ (asPoly 5 [3, 2, 1]).natDegree = deg [3, 2, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 2, 1] (by decide)
theorem factor2_2 : (asPoly 5 [3, 0, 4, 4, 1, 1, 4, 2, 4, 1, 2, 2, 2, 4, 0, 4, 3, 2, 1, 2, 0, 1, 1, 4, 2, 2, 3, 4, 3, 3, 1, 2, 4, 1, 3, 4, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 2, 4, 3, 2, 1, 4, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 4, 2, 4, 0, 2, 2, 3, 4, 3, 3, 3, 0, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 2, 0, 2, 4, 3, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 0, 4, 4, 1, 1, 4, 2, 4, 1, 2, 2, 2, 4, 0, 4, 3, 2, 1, 2, 0, 1, 1, 4, 2, 2, 3, 4, 3, 3, 1, 2, 4, 1, 3, 4, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 2, 4, 3, 2, 1, 4, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 4, 2, 4, 0, 2, 2, 3, 4, 3, 3, 3, 0, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 2, 0, 2, 4, 3, 0, 1]) ∧ (asPoly 5 [3, 0, 4, 4, 1, 1, 4, 2, 4, 1, 2, 2, 2, 4, 0, 4, 3, 2, 1, 2, 0, 1, 1, 4, 2, 2, 3, 4, 3, 3, 1, 2, 4, 1, 3, 4, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 2, 4, 3, 2, 1, 4, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 4, 2, 4, 0, 2, 2, 3, 4, 3, 3, 3, 0, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 2, 0, 2, 4, 3, 0, 1]).natDegree = deg [3, 0, 4, 4, 1, 1, 4, 2, 4, 1, 2, 2, 2, 4, 0, 4, 3, 2, 1, 2, 0, 1, 1, 4, 2, 2, 3, 4, 3, 3, 1, 2, 4, 1, 3, 4, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 2, 4, 3, 2, 1, 4, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 4, 2, 4, 0, 2, 2, 3, 4, 3, 3, 3, 0, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 2, 0, 2, 4, 3, 0, 1] := by
  exact certifiedToList 5 95 Factor228.F [3, 0, 4, 4, 1, 1, 4, 2, 4, 1, 2, 2, 2, 4, 0, 4, 3, 2, 1, 2, 0, 1, 1, 4, 2, 2, 3, 4, 3, 3, 1, 2, 4, 1, 3, 4, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 2, 4, 3, 2, 1, 4, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 4, 2, 4, 0, 2, 2, 3, 4, 3, 3, 3, 0, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 2, 0, 2, 4, 3, 0, 1] (by decide) (by decide) Factor228.certified
theorem product2 : factorsProduct 5 [[3, 2, 1], [3, 0, 4, 4, 1, 1, 4, 2, 4, 1, 2, 2, 2, 4, 0, 4, 3, 2, 1, 2, 0, 1, 1, 4, 2, 2, 3, 4, 3, 3, 1, 2, 4, 1, 3, 4, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 2, 4, 3, 2, 1, 4, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 4, 2, 4, 0, 2, 2, 3, 4, 3, 3, 3, 0, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 2, 0, 2, 4, 3, 0, 1]] = RowsP5.row97 := by
  decide

theorem order : Irreducible (pascal ℚ 97).charpoly := by
  apply certifyOrderOfFactors 97 (by decide) [(3, [[2, 1], [2, 2, 0, 2, 0, 2, 1, 0, 2, 1, 1, 1], [2, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 2, 1], [1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 2, 1, 0, 1, 1, 2, 1, 1, 2, 2, 0, 2, 0, 1, 2, 0, 0, 1, 2, 2, 2, 1, 0, 1, 1, 2, 0, 1]]), (5, [[3, 2, 1], [3, 0, 4, 4, 1, 1, 4, 2, 4, 1, 2, 2, 2, 4, 0, 4, 3, 2, 1, 2, 0, 1, 1, 4, 2, 2, 3, 4, 3, 3, 1, 2, 4, 1, 3, 4, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 2, 4, 3, 2, 1, 4, 1, 0, 3, 3, 2, 1, 2, 0, 1, 1, 4, 2, 4, 0, 2, 2, 3, 4, 3, 3, 3, 0, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2, 2, 0, 2, 4, 3, 0, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 97 3 _ _ RowsP3.rowChecked97 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
    · refine ⟨by norm_num, ?_, certifyReduction 97 5 _ _ RowsP5.rowChecked97 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
  · decide

end ShiftedPascal.Order97
