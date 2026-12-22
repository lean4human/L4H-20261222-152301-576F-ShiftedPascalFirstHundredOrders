import Factors16
import Factors17
import PackedAssembly
import RowsP2
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order47

theorem factor1_1 : (asPoly 2 [1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1]) ∧ (asPoly 2 [1, 1, 1]).natDegree = deg [1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]).natDegree = deg [1, 1, 0, 1, 1, 1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]).natDegree = deg [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] := by
  exact certifiedToList 2 36 Factor48.F [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] (by decide) (by decide) Factor48.certified
theorem product1 : factorsProduct 2 [[1, 1, 1], [1, 1, 0, 1, 1, 1, 0, 0, 1, 1], [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]] = RowsP2.row47 := by
  decide

theorem factor2_1 : (asPoly 5 [3, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 1]) ∧ (asPoly 5 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 1] (by decide)
theorem factor2_2 : (asPoly 5 [1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 1, 0, 1]) ∧ (asPoly 5 [1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 1, 0, 1] (by decide)
theorem factor2_3 : (asPoly 5 [1, 1, 1, 1, 3, 0, 4, 2, 3, 2, 3, 0, 4, 1, 2, 4, 0, 4, 1, 4, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 1, 1, 1, 3, 0, 4, 2, 3, 2, 3, 0, 4, 1, 2, 4, 0, 4, 1, 4, 2, 1]) ∧ (asPoly 5 [1, 1, 1, 1, 3, 0, 4, 2, 3, 2, 3, 0, 4, 1, 2, 4, 0, 4, 1, 4, 2, 1]).natDegree = deg [1, 1, 1, 1, 3, 0, 4, 2, 3, 2, 3, 0, 4, 1, 2, 4, 0, 4, 1, 4, 2, 1] := by
  exact certifiedToList 5 21 Factor49.F [1, 1, 1, 1, 3, 0, 4, 2, 3, 2, 3, 0, 4, 1, 2, 4, 0, 4, 1, 4, 2, 1] (by decide) (by decide) Factor49.certified
theorem factor2_4 : (asPoly 5 [3, 2, 2, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 3, 3, 3, 4, 3, 4, 4, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 2, 2, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 3, 3, 3, 4, 3, 4, 4, 0, 2, 1]) ∧ (asPoly 5 [3, 2, 2, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 3, 3, 3, 4, 3, 4, 4, 0, 2, 1]).natDegree = deg [3, 2, 2, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 3, 3, 3, 4, 3, 4, 4, 0, 2, 1] := by
  exact certifiedToList 5 22 Factor50.F [3, 2, 2, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 3, 3, 3, 4, 3, 4, 4, 0, 2, 1] (by decide) (by decide) Factor50.certified
theorem product2 : factorsProduct 5 [[3, 1], [1, 1, 0, 1], [1, 1, 1, 1, 3, 0, 4, 2, 3, 2, 3, 0, 4, 1, 2, 4, 0, 4, 1, 4, 2, 1], [3, 2, 2, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 3, 3, 3, 4, 3, 4, 4, 0, 2, 1]] = RowsP5.row47 := by
  decide

theorem order : Irreducible (pascal ℚ 47).charpoly := by
  apply certifyOrderOfFactors 47 (by decide) [(2, [[1, 1, 1], [1, 1, 0, 1, 1, 1, 0, 0, 1, 1], [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]]), (5, [[3, 1], [1, 1, 0, 1], [1, 1, 1, 1, 3, 0, 4, 2, 3, 2, 3, 0, 4, 1, 2, 4, 0, 4, 1, 4, 2, 1], [3, 2, 2, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 3, 3, 3, 4, 3, 4, 4, 0, 2, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 47 2 _ _ RowsP2.rowChecked47 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
    · refine ⟨by norm_num, ?_, certifyReduction 47 5 _ _ RowsP5.rowChecked47 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
  · decide

end ShiftedPascal.Order47
