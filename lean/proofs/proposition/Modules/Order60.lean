import Factors31
import PackedAssembly
import RowsP2
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order60

theorem factor1_1 : (asPoly 2 [1, 1, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 1]).natDegree = deg [1, 1, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1]).natDegree = deg [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1] := by
  exact certifiedToList 2 55 Factor91.F [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1] (by decide) (by decide) Factor91.certified
theorem product1 : factorsProduct 2 [[1, 1, 0, 1, 1, 1], [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1]] = RowsP2.row60 := by
  decide

theorem factor2_1 : (asPoly 7 [3, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 1]) ∧ (asPoly 7 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [3, 1] (by decide)
theorem factor2_2 : (asPoly 7 [6, 1]).Monic ∧
    Irreducible (asPoly 7 [6, 1]) ∧ (asPoly 7 [6, 1]).natDegree = deg [6, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [6, 1] (by decide)
theorem factor2_3 : (asPoly 7 [4, 5, 5, 3, 1, 4, 6, 4, 3, 2, 3, 2, 0, 2, 1, 4, 2, 5, 1]).Monic ∧
    Irreducible (asPoly 7 [4, 5, 5, 3, 1, 4, 6, 4, 3, 2, 3, 2, 0, 2, 1, 4, 2, 5, 1]) ∧ (asPoly 7 [4, 5, 5, 3, 1, 4, 6, 4, 3, 2, 3, 2, 0, 2, 1, 4, 2, 5, 1]).natDegree = deg [4, 5, 5, 3, 1, 4, 6, 4, 3, 2, 3, 2, 0, 2, 1, 4, 2, 5, 1] := by
  exact certifiedToList 7 18 Factor92.F [4, 5, 5, 3, 1, 4, 6, 4, 3, 2, 3, 2, 0, 2, 1, 4, 2, 5, 1] (by decide) (by decide) Factor92.certified
theorem factor2_4 : (asPoly 7 [4, 0, 2, 2, 6, 2, 4, 1, 2, 3, 6, 6, 5, 6, 5, 3, 4, 5, 1, 1, 6, 2, 3, 5, 2, 4, 1, 5, 3, 0, 4, 3, 5, 0, 3, 0, 1, 5, 2, 4, 1]).Monic ∧
    Irreducible (asPoly 7 [4, 0, 2, 2, 6, 2, 4, 1, 2, 3, 6, 6, 5, 6, 5, 3, 4, 5, 1, 1, 6, 2, 3, 5, 2, 4, 1, 5, 3, 0, 4, 3, 5, 0, 3, 0, 1, 5, 2, 4, 1]) ∧ (asPoly 7 [4, 0, 2, 2, 6, 2, 4, 1, 2, 3, 6, 6, 5, 6, 5, 3, 4, 5, 1, 1, 6, 2, 3, 5, 2, 4, 1, 5, 3, 0, 4, 3, 5, 0, 3, 0, 1, 5, 2, 4, 1]).natDegree = deg [4, 0, 2, 2, 6, 2, 4, 1, 2, 3, 6, 6, 5, 6, 5, 3, 4, 5, 1, 1, 6, 2, 3, 5, 2, 4, 1, 5, 3, 0, 4, 3, 5, 0, 3, 0, 1, 5, 2, 4, 1] := by
  exact certifiedToList 7 40 Factor93.F [4, 0, 2, 2, 6, 2, 4, 1, 2, 3, 6, 6, 5, 6, 5, 3, 4, 5, 1, 1, 6, 2, 3, 5, 2, 4, 1, 5, 3, 0, 4, 3, 5, 0, 3, 0, 1, 5, 2, 4, 1] (by decide) (by decide) Factor93.certified
theorem product2 : factorsProduct 7 [[3, 1], [6, 1], [4, 5, 5, 3, 1, 4, 6, 4, 3, 2, 3, 2, 0, 2, 1, 4, 2, 5, 1], [4, 0, 2, 2, 6, 2, 4, 1, 2, 3, 6, 6, 5, 6, 5, 3, 4, 5, 1, 1, 6, 2, 3, 5, 2, 4, 1, 5, 3, 0, 4, 3, 5, 0, 3, 0, 1, 5, 2, 4, 1]] = RowsP7.row60 := by
  decide

theorem order : Irreducible (pascal ℚ 60).charpoly := by
  apply certifyOrderOfFactors 60 (by decide) [(2, [[1, 1, 0, 1, 1, 1], [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1]]), (7, [[3, 1], [6, 1], [4, 5, 5, 3, 1, 4, 6, 4, 3, 2, 3, 2, 0, 2, 1, 4, 2, 5, 1], [4, 0, 2, 2, 6, 2, 4, 1, 2, 3, 6, 6, 5, 6, 5, 3, 4, 5, 1, 1, 6, 2, 3, 5, 2, 4, 1, 5, 3, 0, 4, 3, 5, 0, 3, 0, 1, 5, 2, 4, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 60 2 _ _ RowsP2.rowChecked60 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
    · refine ⟨by norm_num, ?_, certifyReduction 60 7 _ _ RowsP7.rowChecked60 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
  · decide

end ShiftedPascal.Order60
