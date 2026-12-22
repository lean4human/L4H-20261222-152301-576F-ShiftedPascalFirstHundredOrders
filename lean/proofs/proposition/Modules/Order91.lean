import Factors4
import Factors66
import Factors67
import PackedAssembly
import RowsP2
import RowsP3
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order91

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]).natDegree = deg [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] := by
  exact certifiedToList 2 30 Factor12.F [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] (by decide) (by decide) Factor12.certified
theorem factor1_3 : (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1]).natDegree = deg [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1] := by
  exact certifiedToList 2 60 Factor197.F [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1] (by decide) (by decide) Factor197.certified
theorem product1 : factorsProduct 2 [[1, 1], [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1]] = RowsP2.row91 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 1, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 0, 2, 1]) ∧ (asPoly 3 [1, 1, 0, 2, 1]).natDegree = deg [1, 1, 0, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 0, 2, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 1, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 1, 0, 1, 1]) ∧ (asPoly 3 [1, 1, 1, 0, 1, 1]).natDegree = deg [1, 1, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 1, 0, 1, 1] (by decide)
theorem factor2_3 : (asPoly 3 [2, 2, 1, 2, 0, 1, 2, 2, 0, 2, 2, 0, 0, 1, 0, 2, 1, 2, 2, 1, 2, 1, 0, 2, 1, 1, 0, 0, 0, 1, 1, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1, 2, 0, 1, 2, 2, 0, 2, 2, 0, 0, 1, 0, 2, 1, 2, 2, 1, 2, 1, 0, 2, 1, 1, 0, 0, 0, 1, 1, 2, 1, 1]) ∧ (asPoly 3 [2, 2, 1, 2, 0, 1, 2, 2, 0, 2, 2, 0, 0, 1, 0, 2, 1, 2, 2, 1, 2, 1, 0, 2, 1, 1, 0, 0, 0, 1, 1, 2, 1, 1]).natDegree = deg [2, 2, 1, 2, 0, 1, 2, 2, 0, 2, 2, 0, 0, 1, 0, 2, 1, 2, 2, 1, 2, 1, 0, 2, 1, 1, 0, 0, 0, 1, 1, 2, 1, 1] := by
  exact certifiedToList 3 33 Factor198.F [2, 2, 1, 2, 0, 1, 2, 2, 0, 2, 2, 0, 0, 1, 0, 2, 1, 2, 2, 1, 2, 1, 0, 2, 1, 1, 0, 0, 0, 1, 1, 2, 1, 1] (by decide) (by decide) Factor198.certified
theorem factor2_4 : (asPoly 3 [1, 2, 0, 2, 0, 1, 1, 1, 1, 1, 2, 0, 1, 0, 0, 1, 2, 1, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1, 1, 2, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 0, 2, 0, 1, 1, 1, 1, 1, 2, 0, 1, 0, 0, 1, 2, 1, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1, 1, 2, 1, 1, 1]) ∧ (asPoly 3 [1, 2, 0, 2, 0, 1, 1, 1, 1, 1, 2, 0, 1, 0, 0, 1, 2, 1, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1, 1, 2, 1, 1, 1]).natDegree = deg [1, 2, 0, 2, 0, 1, 1, 1, 1, 1, 2, 0, 1, 0, 0, 1, 2, 1, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1, 1, 2, 1, 1, 1] := by
  exact certifiedToList 3 49 Factor199.F [1, 2, 0, 2, 0, 1, 1, 1, 1, 1, 2, 0, 1, 0, 0, 1, 2, 1, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1, 1, 2, 1, 1, 1] (by decide) (by decide) Factor199.certified
theorem product2 : factorsProduct 3 [[1, 1, 0, 2, 1], [1, 1, 1, 0, 1, 1], [2, 2, 1, 2, 0, 1, 2, 2, 0, 2, 2, 0, 0, 1, 0, 2, 1, 2, 2, 1, 2, 1, 0, 2, 1, 1, 0, 0, 0, 1, 1, 2, 1, 1], [1, 2, 0, 2, 0, 1, 1, 1, 1, 1, 2, 0, 1, 0, 0, 1, 2, 1, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1, 1, 2, 1, 1, 1]] = RowsP3.row91 := by
  decide

theorem order : Irreducible (pascal ℚ 91).charpoly := by
  apply certifyOrderOfFactors 91 (by decide) [(2, [[1, 1], [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1]]), (3, [[1, 1, 0, 2, 1], [1, 1, 1, 0, 1, 1], [2, 2, 1, 2, 0, 1, 2, 2, 0, 2, 2, 0, 0, 1, 0, 2, 1, 2, 2, 1, 2, 1, 0, 2, 1, 1, 0, 0, 0, 1, 1, 2, 1, 1], [1, 2, 0, 2, 0, 1, 1, 1, 1, 1, 2, 0, 1, 0, 0, 1, 2, 1, 1, 2, 2, 1, 1, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1, 1, 2, 1, 1, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 91 2 _ _ RowsP2.rowChecked91 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
    · refine ⟨by norm_num, ?_, certifyReduction 91 3 _ _ RowsP3.rowChecked91 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
  · decide

end ShiftedPascal.Order91
