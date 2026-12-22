import Factors39
import Factors40
import PackedAssembly
import RowsP2
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order68

theorem factor1_1 : (asPoly 2 [1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1]).natDegree = deg [1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1] := by
  exact certifiedToList 2 34 Factor116.F [1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1] (by decide) (by decide) Factor116.certified
theorem factor1_2 : (asPoly 2 [1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1]).natDegree = deg [1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1] := by
  exact certifiedToList 2 34 Factor117.F [1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1] (by decide) (by decide) Factor117.certified
theorem product1 : factorsProduct 2 [[1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1]] = RowsP2.row68 := by
  decide

theorem factor2_1 : (asPoly 7 [2, 1]).Monic ∧
    Irreducible (asPoly 7 [2, 1]) ∧ (asPoly 7 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [2, 1] (by decide)
theorem factor2_2 : (asPoly 7 [3, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 1]) ∧ (asPoly 7 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [3, 1] (by decide)
theorem factor2_3 : (asPoly 7 [5, 1]).Monic ∧
    Irreducible (asPoly 7 [5, 1]) ∧ (asPoly 7 [5, 1]).natDegree = deg [5, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [5, 1] (by decide)
theorem factor2_4 : (asPoly 7 [2, 6, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 7 [2, 6, 0, 1, 1]) ∧ (asPoly 7 [2, 6, 0, 1, 1]).natDegree = deg [2, 6, 0, 1, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [2, 6, 0, 1, 1] (by decide)
theorem factor2_5 : (asPoly 7 [6, 5, 4, 4, 3, 4, 0, 1]).Monic ∧
    Irreducible (asPoly 7 [6, 5, 4, 4, 3, 4, 0, 1]) ∧ (asPoly 7 [6, 5, 4, 4, 3, 4, 0, 1]).natDegree = deg [6, 5, 4, 4, 3, 4, 0, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [6, 5, 4, 4, 3, 4, 0, 1] (by decide)
theorem factor2_6 : (asPoly 7 [6, 1, 2, 4, 5, 4, 0, 5, 3, 1]).Monic ∧
    Irreducible (asPoly 7 [6, 1, 2, 4, 5, 4, 0, 5, 3, 1]) ∧ (asPoly 7 [6, 1, 2, 4, 5, 4, 0, 5, 3, 1]).natDegree = deg [6, 1, 2, 4, 5, 4, 0, 5, 3, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [6, 1, 2, 4, 5, 4, 0, 5, 3, 1] (by decide)
theorem factor2_7 : (asPoly 7 [2, 4, 3, 0, 2, 4, 3, 2, 4, 5, 2, 4, 0, 4, 2, 1, 5, 0, 1, 1, 0, 5, 3, 5, 6, 4, 4, 3, 4, 4, 2, 2, 3, 0, 4, 1, 4, 0, 2, 1, 3, 6, 4, 3, 6, 1]).Monic ∧
    Irreducible (asPoly 7 [2, 4, 3, 0, 2, 4, 3, 2, 4, 5, 2, 4, 0, 4, 2, 1, 5, 0, 1, 1, 0, 5, 3, 5, 6, 4, 4, 3, 4, 4, 2, 2, 3, 0, 4, 1, 4, 0, 2, 1, 3, 6, 4, 3, 6, 1]) ∧ (asPoly 7 [2, 4, 3, 0, 2, 4, 3, 2, 4, 5, 2, 4, 0, 4, 2, 1, 5, 0, 1, 1, 0, 5, 3, 5, 6, 4, 4, 3, 4, 4, 2, 2, 3, 0, 4, 1, 4, 0, 2, 1, 3, 6, 4, 3, 6, 1]).natDegree = deg [2, 4, 3, 0, 2, 4, 3, 2, 4, 5, 2, 4, 0, 4, 2, 1, 5, 0, 1, 1, 0, 5, 3, 5, 6, 4, 4, 3, 4, 4, 2, 2, 3, 0, 4, 1, 4, 0, 2, 1, 3, 6, 4, 3, 6, 1] := by
  exact certifiedToList 7 45 Factor118.F [2, 4, 3, 0, 2, 4, 3, 2, 4, 5, 2, 4, 0, 4, 2, 1, 5, 0, 1, 1, 0, 5, 3, 5, 6, 4, 4, 3, 4, 4, 2, 2, 3, 0, 4, 1, 4, 0, 2, 1, 3, 6, 4, 3, 6, 1] (by decide) (by decide) Factor118.certified
theorem product2 : factorsProduct 7 [[2, 1], [3, 1], [5, 1], [2, 6, 0, 1, 1], [6, 5, 4, 4, 3, 4, 0, 1], [6, 1, 2, 4, 5, 4, 0, 5, 3, 1], [2, 4, 3, 0, 2, 4, 3, 2, 4, 5, 2, 4, 0, 4, 2, 1, 5, 0, 1, 1, 0, 5, 3, 5, 6, 4, 4, 3, 4, 4, 2, 2, 3, 0, 4, 1, 4, 0, 2, 1, 3, 6, 4, 3, 6, 1]] = RowsP7.row68 := by
  decide

theorem order : Irreducible (pascal ℚ 68).charpoly := by
  apply certifyOrderOfFactors 68 (by decide) [(2, [[1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1]]), (7, [[2, 1], [3, 1], [5, 1], [2, 6, 0, 1, 1], [6, 5, 4, 4, 3, 4, 0, 1], [6, 1, 2, 4, 5, 4, 0, 5, 3, 1], [2, 4, 3, 0, 2, 4, 3, 2, 4, 5, 2, 4, 0, 4, 2, 1, 5, 0, 1, 1, 0, 5, 3, 5, 6, 4, 4, 3, 4, 4, 2, 2, 3, 0, 4, 1, 4, 0, 2, 1, 3, 6, 4, 3, 6, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 68 2 _ _ RowsP2.rowChecked68 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
    · refine ⟨by norm_num, ?_, certifyReduction 68 7 _ _ RowsP7.rowChecked68 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
      · exact factor2_6
      · exact factor2_7
  · decide

end ShiftedPascal.Order68
