import Factors4
import PackedAssembly
import RowsP2
import RowsP3
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order28

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]).natDegree = deg [1, 1, 0, 1, 1, 1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1]).natDegree = deg [1, 1, 0, 1, 0, 1, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 1, 1, 1]).natDegree = deg [1, 0, 0, 1, 1, 0, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 1, 0, 1, 1, 1, 1] (by decide)
theorem product1 : factorsProduct 2 [[1, 1], [1, 1, 0, 1, 1, 1, 0, 0, 1, 1], [1, 1, 0, 1, 0, 1, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 1, 1]] = RowsP2.row28 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 0, 0, 1, 2, 2, 0, 1, 2, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 0, 1, 2, 2, 0, 1, 2, 1, 1, 1]) ∧ (asPoly 3 [2, 0, 0, 1, 2, 2, 0, 1, 2, 1, 1, 1]).natDegree = deg [2, 0, 0, 1, 2, 2, 0, 1, 2, 1, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 0, 0, 1, 2, 2, 0, 1, 2, 1, 1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 2, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 2, 1, 1, 1]) ∧ (asPoly 3 [2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 2, 1, 1, 1]).natDegree = deg [2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 2, 1, 1, 1] := by
  exact certifiedToList 3 17 Factor10.F [2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 2, 1, 1, 1] (by decide) (by decide) Factor10.certified
theorem product2 : factorsProduct 3 [[2, 0, 0, 1, 2, 2, 0, 1, 2, 1, 1, 1], [2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 2, 1, 1, 1]] = RowsP3.row28 := by
  decide

theorem order : Irreducible (pascal ℚ 28).charpoly := by
  apply certifyOrderOfFactors 28 (by decide) [(2, [[1, 1], [1, 1, 0, 1, 1, 1, 0, 0, 1, 1], [1, 1, 0, 1, 0, 1, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 1, 1]]), (3, [[2, 0, 0, 1, 2, 2, 0, 1, 2, 1, 1, 1], [2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 2, 1, 1, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 28 2 _ _ RowsP2.rowChecked28 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
    · refine ⟨by norm_num, ?_, certifyReduction 28 3 _ _ RowsP3.rowChecked28 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
  · decide

end ShiftedPascal.Order28
