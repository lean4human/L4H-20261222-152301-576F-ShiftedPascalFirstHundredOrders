import Factors60
import PackedAssembly
import RowsP2
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order84

theorem factor1_1 : (asPoly 2 [1, 1, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 0, 1, 1]).natDegree = deg [1, 1, 1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 0, 0, 1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1]).natDegree = deg [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1] := by
  exact certifiedToList 2 78 Factor178.F [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1] (by decide) (by decide) Factor178.certified
theorem product1 : factorsProduct 2 [[1, 1, 1, 0, 0, 1, 1], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1]] = RowsP2.row84 := by
  decide

theorem factor2_1 : (asPoly 7 [6, 1]).Monic ∧
    Irreducible (asPoly 7 [6, 1]) ∧ (asPoly 7 [6, 1]).natDegree = deg [6, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [6, 1] (by decide)
theorem factor2_2 : (asPoly 7 [6, 0, 3, 1]).Monic ∧
    Irreducible (asPoly 7 [6, 0, 3, 1]) ∧ (asPoly 7 [6, 0, 3, 1]).natDegree = deg [6, 0, 3, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [6, 0, 3, 1] (by decide)
theorem factor2_3 : (asPoly 7 [5, 6, 0, 1, 4, 3, 6, 0, 5, 1]).Monic ∧
    Irreducible (asPoly 7 [5, 6, 0, 1, 4, 3, 6, 0, 5, 1]) ∧ (asPoly 7 [5, 6, 0, 1, 4, 3, 6, 0, 5, 1]).natDegree = deg [5, 6, 0, 1, 4, 3, 6, 0, 5, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [5, 6, 0, 1, 4, 3, 6, 0, 5, 1] (by decide)
theorem factor2_4 : (asPoly 7 [4, 1, 2, 0, 0, 4, 3, 6, 1, 0, 5, 1, 3, 6, 0, 1]).Monic ∧
    Irreducible (asPoly 7 [4, 1, 2, 0, 0, 4, 3, 6, 1, 0, 5, 1, 3, 6, 0, 1]) ∧ (asPoly 7 [4, 1, 2, 0, 0, 4, 3, 6, 1, 0, 5, 1, 3, 6, 0, 1]).natDegree = deg [4, 1, 2, 0, 0, 4, 3, 6, 1, 0, 5, 1, 3, 6, 0, 1] := by
  exact certifiedToList 7 15 Factor179.F [4, 1, 2, 0, 0, 4, 3, 6, 1, 0, 5, 1, 3, 6, 0, 1] (by decide) (by decide) Factor179.certified
theorem factor2_5 : (asPoly 7 [1, 3, 4, 2, 2, 1, 2, 3, 2, 3, 5, 5, 0, 2, 2, 1, 0, 6, 1, 0, 4, 5, 3, 2, 5, 1, 0, 6, 0, 4, 5, 4, 2, 6, 5, 0, 0, 2, 0, 5, 6, 3, 6, 4, 3, 5, 1, 5, 1, 1, 0, 5, 2, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 7 [1, 3, 4, 2, 2, 1, 2, 3, 2, 3, 5, 5, 0, 2, 2, 1, 0, 6, 1, 0, 4, 5, 3, 2, 5, 1, 0, 6, 0, 4, 5, 4, 2, 6, 5, 0, 0, 2, 0, 5, 6, 3, 6, 4, 3, 5, 1, 5, 1, 1, 0, 5, 2, 2, 1, 1]) ∧ (asPoly 7 [1, 3, 4, 2, 2, 1, 2, 3, 2, 3, 5, 5, 0, 2, 2, 1, 0, 6, 1, 0, 4, 5, 3, 2, 5, 1, 0, 6, 0, 4, 5, 4, 2, 6, 5, 0, 0, 2, 0, 5, 6, 3, 6, 4, 3, 5, 1, 5, 1, 1, 0, 5, 2, 2, 1, 1]).natDegree = deg [1, 3, 4, 2, 2, 1, 2, 3, 2, 3, 5, 5, 0, 2, 2, 1, 0, 6, 1, 0, 4, 5, 3, 2, 5, 1, 0, 6, 0, 4, 5, 4, 2, 6, 5, 0, 0, 2, 0, 5, 6, 3, 6, 4, 3, 5, 1, 5, 1, 1, 0, 5, 2, 2, 1, 1] := by
  exact certifiedToList 7 55 Factor180.F [1, 3, 4, 2, 2, 1, 2, 3, 2, 3, 5, 5, 0, 2, 2, 1, 0, 6, 1, 0, 4, 5, 3, 2, 5, 1, 0, 6, 0, 4, 5, 4, 2, 6, 5, 0, 0, 2, 0, 5, 6, 3, 6, 4, 3, 5, 1, 5, 1, 1, 0, 5, 2, 2, 1, 1] (by decide) (by decide) Factor180.certified
theorem product2 : factorsProduct 7 [[6, 1], [6, 1], [6, 0, 3, 1], [5, 6, 0, 1, 4, 3, 6, 0, 5, 1], [4, 1, 2, 0, 0, 4, 3, 6, 1, 0, 5, 1, 3, 6, 0, 1], [1, 3, 4, 2, 2, 1, 2, 3, 2, 3, 5, 5, 0, 2, 2, 1, 0, 6, 1, 0, 4, 5, 3, 2, 5, 1, 0, 6, 0, 4, 5, 4, 2, 6, 5, 0, 0, 2, 0, 5, 6, 3, 6, 4, 3, 5, 1, 5, 1, 1, 0, 5, 2, 2, 1, 1]] = RowsP7.row84 := by
  decide

theorem order : Irreducible (pascal ℚ 84).charpoly := by
  apply certifyOrderOfFactors 84 (by decide) [(2, [[1, 1, 1, 0, 0, 1, 1], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1]]), (7, [[6, 1], [6, 1], [6, 0, 3, 1], [5, 6, 0, 1, 4, 3, 6, 0, 5, 1], [4, 1, 2, 0, 0, 4, 3, 6, 1, 0, 5, 1, 3, 6, 0, 1], [1, 3, 4, 2, 2, 1, 2, 3, 2, 3, 5, 5, 0, 2, 2, 1, 0, 6, 1, 0, 4, 5, 3, 2, 5, 1, 0, 6, 0, 4, 5, 4, 2, 6, 5, 0, 0, 2, 0, 5, 6, 3, 6, 4, 3, 5, 1, 5, 1, 1, 0, 5, 2, 2, 1, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 84 2 _ _ RowsP2.rowChecked84 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
    · refine ⟨by norm_num, ?_, certifyReduction 84 7 _ _ RowsP7.rowChecked84 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
  · decide

end ShiftedPascal.Order84
