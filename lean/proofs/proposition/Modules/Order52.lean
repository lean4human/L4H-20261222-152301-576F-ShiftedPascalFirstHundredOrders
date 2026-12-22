import Factors21
import Factors22
import PackedAssembly
import RowsP3
import RowsP5
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order52

theorem factor1_1 : (asPoly 3 [2, 1, 1, 1, 0, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1, 1, 0, 0, 2, 1]) ∧ (asPoly 3 [2, 1, 1, 1, 0, 0, 2, 1]).natDegree = deg [2, 1, 1, 1, 0, 0, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 1, 1, 0, 0, 2, 1] (by decide)
theorem factor1_2 : (asPoly 3 [1, 2, 0, 2, 1, 2, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 0, 2, 1, 2, 1, 0, 1]) ∧ (asPoly 3 [1, 2, 0, 2, 1, 2, 1, 0, 1]).natDegree = deg [1, 2, 0, 2, 1, 2, 1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 0, 2, 1, 2, 1, 0, 1] (by decide)
theorem factor1_3 : (asPoly 3 [1, 2, 1, 1, 1, 0, 2, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 1, 1, 1, 0, 2, 0, 1, 1]) ∧ (asPoly 3 [1, 2, 1, 1, 1, 0, 2, 0, 1, 1]).natDegree = deg [1, 2, 1, 1, 1, 0, 2, 0, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 1, 1, 1, 0, 2, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 3 [2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 1]) ∧ (asPoly 3 [2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 1]).natDegree = deg [2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 1] := by
  exact certifiedToList 3 28 Factor62.F [2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 1] (by decide) (by decide) Factor62.certified
theorem product1 : factorsProduct 3 [[2, 1, 1, 1, 0, 0, 2, 1], [1, 2, 0, 2, 1, 2, 1, 0, 1], [1, 2, 1, 1, 1, 0, 2, 0, 1, 1], [2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 1]] = RowsP3.row52 := by
  decide

theorem factor2_1 : (asPoly 5 [2, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 0, 1]) ∧ (asPoly 5 [2, 0, 1]).natDegree = deg [2, 0, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 0, 1] (by decide)
theorem factor2_2 : (asPoly 5 [3, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 0, 1]) ∧ (asPoly 5 [3, 0, 1]).natDegree = deg [3, 0, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 0, 1] (by decide)
theorem factor2_3 : (asPoly 5 [2, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 4, 1]) ∧ (asPoly 5 [2, 4, 1]).natDegree = deg [2, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 4, 1] (by decide)
theorem factor2_4 : (asPoly 5 [1, 3, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 3, 1, 1]) ∧ (asPoly 5 [1, 3, 1, 1]).natDegree = deg [1, 3, 1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 3, 1, 1] (by decide)
theorem factor2_5 : (asPoly 5 [2, 4, 3, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 4, 3, 1, 1]) ∧ (asPoly 5 [2, 4, 3, 1, 1]).natDegree = deg [2, 4, 3, 1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 4, 3, 1, 1] (by decide)
theorem factor2_6 : (asPoly 5 [3, 4, 1, 2, 2, 1, 1, 0, 1, 3, 3, 4, 4, 2, 2, 3, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 4, 1, 2, 2, 1, 1, 0, 1, 3, 3, 4, 4, 2, 2, 3, 0, 1]) ∧ (asPoly 5 [3, 4, 1, 2, 2, 1, 1, 0, 1, 3, 3, 4, 4, 2, 2, 3, 0, 1]).natDegree = deg [3, 4, 1, 2, 2, 1, 1, 0, 1, 3, 3, 4, 4, 2, 2, 3, 0, 1] := by
  exact certifiedToList 5 17 Factor63.F [3, 4, 1, 2, 2, 1, 1, 0, 1, 3, 3, 4, 4, 2, 2, 3, 0, 1] (by decide) (by decide) Factor63.certified
theorem factor2_7 : (asPoly 5 [3, 0, 4, 0, 1, 0, 4, 4, 0, 2, 0, 2, 2, 3, 0, 4, 4, 2, 0, 2, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 0, 4, 0, 1, 0, 4, 4, 0, 2, 0, 2, 2, 3, 0, 4, 4, 2, 0, 2, 0, 1, 1]) ∧ (asPoly 5 [3, 0, 4, 0, 1, 0, 4, 4, 0, 2, 0, 2, 2, 3, 0, 4, 4, 2, 0, 2, 0, 1, 1]).natDegree = deg [3, 0, 4, 0, 1, 0, 4, 4, 0, 2, 0, 2, 2, 3, 0, 4, 4, 2, 0, 2, 0, 1, 1] := by
  exact certifiedToList 5 22 Factor64.F [3, 0, 4, 0, 1, 0, 4, 4, 0, 2, 0, 2, 2, 3, 0, 4, 4, 2, 0, 2, 0, 1, 1] (by decide) (by decide) Factor64.certified
theorem product2 : factorsProduct 5 [[2, 0, 1], [3, 0, 1], [2, 4, 1], [1, 3, 1, 1], [2, 4, 3, 1, 1], [3, 4, 1, 2, 2, 1, 1, 0, 1, 3, 3, 4, 4, 2, 2, 3, 0, 1], [3, 0, 4, 0, 1, 0, 4, 4, 0, 2, 0, 2, 2, 3, 0, 4, 4, 2, 0, 2, 0, 1, 1]] = RowsP5.row52 := by
  decide

theorem factor3_1 : (asPoly 7 [3, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 0, 2, 1]) ∧ (asPoly 7 [3, 0, 2, 1]).natDegree = deg [3, 0, 2, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [3, 0, 2, 1] (by decide)
theorem factor3_2 : (asPoly 7 [5, 2, 5, 3, 1, 1, 3, 1, 0, 1, 0, 4, 2, 2, 2, 5, 5, 3, 2, 1, 0, 1, 2, 4, 3, 6, 6, 2, 1, 6, 1, 5, 2, 1, 4, 1, 4, 5, 4, 0, 5, 1, 6, 0, 5, 5, 6, 2, 6, 1]).Monic ∧
    Irreducible (asPoly 7 [5, 2, 5, 3, 1, 1, 3, 1, 0, 1, 0, 4, 2, 2, 2, 5, 5, 3, 2, 1, 0, 1, 2, 4, 3, 6, 6, 2, 1, 6, 1, 5, 2, 1, 4, 1, 4, 5, 4, 0, 5, 1, 6, 0, 5, 5, 6, 2, 6, 1]) ∧ (asPoly 7 [5, 2, 5, 3, 1, 1, 3, 1, 0, 1, 0, 4, 2, 2, 2, 5, 5, 3, 2, 1, 0, 1, 2, 4, 3, 6, 6, 2, 1, 6, 1, 5, 2, 1, 4, 1, 4, 5, 4, 0, 5, 1, 6, 0, 5, 5, 6, 2, 6, 1]).natDegree = deg [5, 2, 5, 3, 1, 1, 3, 1, 0, 1, 0, 4, 2, 2, 2, 5, 5, 3, 2, 1, 0, 1, 2, 4, 3, 6, 6, 2, 1, 6, 1, 5, 2, 1, 4, 1, 4, 5, 4, 0, 5, 1, 6, 0, 5, 5, 6, 2, 6, 1] := by
  exact certifiedToList 7 49 Factor65.F [5, 2, 5, 3, 1, 1, 3, 1, 0, 1, 0, 4, 2, 2, 2, 5, 5, 3, 2, 1, 0, 1, 2, 4, 3, 6, 6, 2, 1, 6, 1, 5, 2, 1, 4, 1, 4, 5, 4, 0, 5, 1, 6, 0, 5, 5, 6, 2, 6, 1] (by decide) (by decide) Factor65.certified
theorem product3 : factorsProduct 7 [[3, 0, 2, 1], [5, 2, 5, 3, 1, 1, 3, 1, 0, 1, 0, 4, 2, 2, 2, 5, 5, 3, 2, 1, 0, 1, 2, 4, 3, 6, 6, 2, 1, 6, 1, 5, 2, 1, 4, 1, 4, 5, 4, 0, 5, 1, 6, 0, 5, 5, 6, 2, 6, 1]] = RowsP7.row52 := by
  decide

theorem order : Irreducible (pascal ℚ 52).charpoly := by
  apply certifyOrderOfFactors 52 (by decide) [(3, [[2, 1, 1, 1, 0, 0, 2, 1], [1, 2, 0, 2, 1, 2, 1, 0, 1], [1, 2, 1, 1, 1, 0, 2, 0, 1, 1], [2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 1]]), (5, [[2, 0, 1], [3, 0, 1], [2, 4, 1], [1, 3, 1, 1], [2, 4, 3, 1, 1], [3, 4, 1, 2, 2, 1, 1, 0, 1, 3, 3, 4, 4, 2, 2, 3, 0, 1], [3, 0, 4, 0, 1, 0, 4, 4, 0, 2, 0, 2, 2, 3, 0, 4, 4, 2, 0, 2, 0, 1, 1]]), (7, [[3, 0, 2, 1], [5, 2, 5, 3, 1, 1, 3, 1, 0, 1, 0, 4, 2, 2, 2, 5, 5, 3, 2, 1, 0, 1, 2, 4, 3, 6, 6, 2, 1, 6, 1, 5, 2, 1, 4, 1, 4, 5, 4, 0, 5, 1, 6, 0, 5, 5, 6, 2, 6, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 52 3 _ _ RowsP3.rowChecked52 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
    · refine ⟨by norm_num, ?_, certifyReduction 52 5 _ _ RowsP5.rowChecked52 product2⟩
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
    · refine ⟨by norm_num, ?_, certifyReduction 52 7 _ _ RowsP7.rowChecked52 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
  · decide

end ShiftedPascal.Order52
