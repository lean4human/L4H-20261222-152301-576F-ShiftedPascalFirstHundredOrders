import Factors48
import Factors49
import PackedAssembly
import RowsP2
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order75

theorem factor1_1 : (asPoly 2 [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1]).natDegree = deg [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1] := by
  exact certifiedToList 2 15 Factor142.F [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1] (by decide) (by decide) Factor142.certified
theorem factor1_2 : (asPoly 2 [1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1]).natDegree = deg [1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1] := by
  exact certifiedToList 2 15 Factor143.F [1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1] (by decide) (by decide) Factor143.certified
theorem factor1_3 : (asPoly 2 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1]).natDegree = deg [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1] := by
  exact certifiedToList 2 15 Factor144.F [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1] (by decide) (by decide) Factor144.certified
theorem factor1_4 : (asPoly 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1]).natDegree = deg [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1] := by
  exact certifiedToList 2 15 Factor145.F [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1] (by decide) (by decide) Factor145.certified
theorem factor1_5 : (asPoly 2 [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1]).natDegree = deg [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1] := by
  exact certifiedToList 2 15 Factor146.F [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1] (by decide) (by decide) Factor146.certified
theorem product1 : factorsProduct 2 [[1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1], [1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1], [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1]] = RowsP2.row75 := by
  decide

theorem factor2_1 : (asPoly 5 [3, 0, 2, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 0, 2, 3, 1]) ∧ (asPoly 5 [3, 0, 2, 3, 1]).natDegree = deg [3, 0, 2, 3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 0, 2, 3, 1] (by decide)
theorem factor2_2 : (asPoly 5 [4, 4, 4, 4, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 4, 4, 4, 4, 1]) ∧ (asPoly 5 [4, 4, 4, 4, 4, 1]).natDegree = deg [4, 4, 4, 4, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 4, 4, 4, 4, 1] (by decide)
theorem factor2_3 : (asPoly 5 [3, 0, 3, 2, 2, 1, 0, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 0, 3, 2, 2, 1, 0, 4, 1]) ∧ (asPoly 5 [3, 0, 3, 2, 2, 1, 0, 4, 1]).natDegree = deg [3, 0, 3, 2, 2, 1, 0, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 0, 3, 2, 2, 1, 0, 4, 1] (by decide)
theorem factor2_4 : (asPoly 5 [4, 3, 2, 2, 4, 0, 0, 2, 0, 0, 0, 2, 3, 2, 4, 1, 3, 3, 1, 0, 1, 3, 3, 4, 0, 4, 1, 2, 0, 3, 4, 1, 0, 0, 1, 1, 0, 3, 4, 2, 2, 4, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2, 4, 1, 4, 0, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 3, 2, 2, 4, 0, 0, 2, 0, 0, 0, 2, 3, 2, 4, 1, 3, 3, 1, 0, 1, 3, 3, 4, 0, 4, 1, 2, 0, 3, 4, 1, 0, 0, 1, 1, 0, 3, 4, 2, 2, 4, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2, 4, 1, 4, 0, 4, 1]) ∧ (asPoly 5 [4, 3, 2, 2, 4, 0, 0, 2, 0, 0, 0, 2, 3, 2, 4, 1, 3, 3, 1, 0, 1, 3, 3, 4, 0, 4, 1, 2, 0, 3, 4, 1, 0, 0, 1, 1, 0, 3, 4, 2, 2, 4, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2, 4, 1, 4, 0, 4, 1]).natDegree = deg [4, 3, 2, 2, 4, 0, 0, 2, 0, 0, 0, 2, 3, 2, 4, 1, 3, 3, 1, 0, 1, 3, 3, 4, 0, 4, 1, 2, 0, 3, 4, 1, 0, 0, 1, 1, 0, 3, 4, 2, 2, 4, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2, 4, 1, 4, 0, 4, 1] := by
  exact certifiedToList 5 58 Factor147.F [4, 3, 2, 2, 4, 0, 0, 2, 0, 0, 0, 2, 3, 2, 4, 1, 3, 3, 1, 0, 1, 3, 3, 4, 0, 4, 1, 2, 0, 3, 4, 1, 0, 0, 1, 1, 0, 3, 4, 2, 2, 4, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2, 4, 1, 4, 0, 4, 1] (by decide) (by decide) Factor147.certified
theorem product2 : factorsProduct 5 [[3, 0, 2, 3, 1], [4, 4, 4, 4, 4, 1], [3, 0, 3, 2, 2, 1, 0, 4, 1], [4, 3, 2, 2, 4, 0, 0, 2, 0, 0, 0, 2, 3, 2, 4, 1, 3, 3, 1, 0, 1, 3, 3, 4, 0, 4, 1, 2, 0, 3, 4, 1, 0, 0, 1, 1, 0, 3, 4, 2, 2, 4, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2, 4, 1, 4, 0, 4, 1]] = RowsP5.row75 := by
  decide

theorem order : Irreducible (pascal ℚ 75).charpoly := by
  apply certifyOrderOfFactors 75 (by decide) [(2, [[1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1], [1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1], [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1]]), (5, [[3, 0, 2, 3, 1], [4, 4, 4, 4, 4, 1], [3, 0, 3, 2, 2, 1, 0, 4, 1], [4, 3, 2, 2, 4, 0, 0, 2, 0, 0, 0, 2, 3, 2, 4, 1, 3, 3, 1, 0, 1, 3, 3, 4, 0, 4, 1, 2, 0, 3, 4, 1, 0, 0, 1, 1, 0, 3, 4, 2, 2, 4, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2, 4, 1, 4, 0, 4, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 75 2 _ _ RowsP2.rowChecked75 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
    · refine ⟨by norm_num, ?_, certifyReduction 75 5 _ _ RowsP5.rowChecked75 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
  · decide

end ShiftedPascal.Order75
