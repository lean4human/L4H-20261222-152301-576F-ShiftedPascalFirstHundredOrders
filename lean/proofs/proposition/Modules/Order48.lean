import Factors17
import Factors18
import PackedAssembly
import RowsP2
import RowsP3
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order48

theorem factor1_1 : (asPoly 2 [1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1]).natDegree = deg [1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1] := by
  exact certifiedToList 2 24 Factor51.F [1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1] (by decide) (by decide) Factor51.certified
theorem factor1_2 : (asPoly 2 [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]).natDegree = deg [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1] := by
  exact certifiedToList 2 24 Factor52.F [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1] (by decide) (by decide) Factor52.certified
theorem product1 : factorsProduct 2 [[1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1], [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]] = RowsP2.row48 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1, 1]) ∧ (asPoly 3 [2, 1, 1, 1]).natDegree = deg [2, 1, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 0, 2, 2, 2, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 2, 2, 2, 0, 1, 1, 1]) ∧ (asPoly 3 [1, 0, 2, 2, 2, 0, 1, 1, 1]).natDegree = deg [1, 0, 2, 2, 2, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 2, 2, 2, 0, 1, 1, 1] (by decide)
theorem factor2_3 : (asPoly 3 [1, 2, 1, 0, 0, 0, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 1, 0, 0, 0, 2, 1, 1]) ∧ (asPoly 3 [1, 2, 1, 0, 0, 0, 2, 1, 1]).natDegree = deg [1, 2, 1, 0, 0, 0, 2, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 1, 0, 0, 0, 2, 1, 1] (by decide)
theorem factor2_4 : (asPoly 3 [2, 1, 1, 2, 1, 2, 2, 1, 2, 0, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1, 2, 1, 2, 2, 1, 2, 0, 0, 2, 1]) ∧ (asPoly 3 [2, 1, 1, 2, 1, 2, 2, 1, 2, 0, 0, 2, 1]).natDegree = deg [2, 1, 1, 2, 1, 2, 2, 1, 2, 0, 0, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 1, 2, 1, 2, 2, 1, 2, 0, 0, 2, 1] (by decide)
theorem factor2_5 : (asPoly 3 [1, 0, 0, 1, 2, 1, 1, 0, 0, 2, 2, 2, 1, 2, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 0, 1, 2, 1, 1, 0, 0, 2, 2, 2, 1, 2, 1, 1, 1, 1]) ∧ (asPoly 3 [1, 0, 0, 1, 2, 1, 1, 0, 0, 2, 2, 2, 1, 2, 1, 1, 1, 1]).natDegree = deg [1, 0, 0, 1, 2, 1, 1, 0, 0, 2, 2, 2, 1, 2, 1, 1, 1, 1] := by
  exact certifiedToList 3 17 Factor53.F [1, 0, 0, 1, 2, 1, 1, 0, 0, 2, 2, 2, 1, 2, 1, 1, 1, 1] (by decide) (by decide) Factor53.certified
theorem product2 : factorsProduct 3 [[2, 1, 1, 1], [1, 0, 2, 2, 2, 0, 1, 1, 1], [1, 2, 1, 0, 0, 0, 2, 1, 1], [2, 1, 1, 2, 1, 2, 2, 1, 2, 0, 0, 2, 1], [1, 0, 0, 1, 2, 1, 1, 0, 0, 2, 2, 2, 1, 2, 1, 1, 1, 1]] = RowsP3.row48 := by
  decide

theorem order : Irreducible (pascal ℚ 48).charpoly := by
  apply certifyOrderOfFactors 48 (by decide) [(2, [[1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1], [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]]), (3, [[2, 1, 1, 1], [1, 0, 2, 2, 2, 0, 1, 1, 1], [1, 2, 1, 0, 0, 0, 2, 1, 1], [2, 1, 1, 2, 1, 2, 2, 1, 2, 0, 0, 2, 1], [1, 0, 0, 1, 2, 1, 1, 0, 0, 2, 2, 2, 1, 2, 1, 1, 1, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 48 2 _ _ RowsP2.rowChecked48 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
    · refine ⟨by norm_num, ?_, certifyReduction 48 3 _ _ RowsP3.rowChecked48 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
  · decide

end ShiftedPascal.Order48
