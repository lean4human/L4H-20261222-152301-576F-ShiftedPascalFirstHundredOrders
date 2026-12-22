import Factors5
import PackedAssembly
import RowsP2
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order31

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1]).natDegree = deg [1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 0, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 0, 1]).natDegree = deg [1, 1, 0, 0, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 0, 0, 0, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 0, 0, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 0, 0, 1]).natDegree = deg [1, 0, 0, 1, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 0, 0, 1] (by decide)
theorem factor1_6 : (asPoly 2 [1, 1, 1, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 1, 0, 1]).natDegree = deg [1, 1, 1, 0, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 0, 1, 0, 1] (by decide)
theorem factor1_7 : (asPoly 2 [1, 1, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 1, 0, 1] (by decide)
theorem product1 : factorsProduct 2 [[1, 1], [1, 1, 0, 1], [1, 0, 1, 1], [1, 1, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 1], [1, 1, 1, 0, 1, 0, 1], [1, 1, 0, 1, 1, 0, 1]] = RowsP2.row31 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1]) ∧ (asPoly 3 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 2, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 2, 1, 1]) ∧ (asPoly 3 [2, 2, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 2, 1, 1]).natDegree = deg [2, 2, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 2, 1, 1] := by
  exact certifiedToList 3 29 Factor13.F [2, 2, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 2, 1, 1] (by decide) (by decide) Factor13.certified
theorem product2 : factorsProduct 3 [[2, 1], [2, 1], [2, 2, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 2, 1, 1]] = RowsP3.row31 := by
  decide

theorem factor3_1 : (asPoly 5 [2, 4, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 4, 2, 1]) ∧ (asPoly 5 [2, 4, 2, 1]).natDegree = deg [2, 4, 2, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 4, 2, 1] (by decide)
theorem factor3_2 : (asPoly 5 [3, 2, 1, 3, 3, 4, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 2, 1, 3, 3, 4, 2, 2, 1]) ∧ (asPoly 5 [3, 2, 1, 3, 3, 4, 2, 2, 1]).natDegree = deg [3, 2, 1, 3, 3, 4, 2, 2, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 2, 1, 3, 3, 4, 2, 2, 1] (by decide)
theorem factor3_3 : (asPoly 5 [4, 3, 2, 3, 1, 0, 1, 0, 2, 2, 3, 2, 4, 3, 1, 3, 0, 2, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 3, 2, 3, 1, 0, 1, 0, 2, 2, 3, 2, 4, 3, 1, 3, 0, 2, 0, 0, 1]) ∧ (asPoly 5 [4, 3, 2, 3, 1, 0, 1, 0, 2, 2, 3, 2, 4, 3, 1, 3, 0, 2, 0, 0, 1]).natDegree = deg [4, 3, 2, 3, 1, 0, 1, 0, 2, 2, 3, 2, 4, 3, 1, 3, 0, 2, 0, 0, 1] := by
  exact certifiedToList 5 20 Factor14.F [4, 3, 2, 3, 1, 0, 1, 0, 2, 2, 3, 2, 4, 3, 1, 3, 0, 2, 0, 0, 1] (by decide) (by decide) Factor14.certified
theorem product3 : factorsProduct 5 [[2, 4, 2, 1], [3, 2, 1, 3, 3, 4, 2, 2, 1], [4, 3, 2, 3, 1, 0, 1, 0, 2, 2, 3, 2, 4, 3, 1, 3, 0, 2, 0, 0, 1]] = RowsP5.row31 := by
  decide

theorem order : Irreducible (pascal ℚ 31).charpoly := by
  apply certifyOrderOfFactors 31 (by decide) [(2, [[1, 1], [1, 1, 0, 1], [1, 0, 1, 1], [1, 1, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 1], [1, 1, 1, 0, 1, 0, 1], [1, 1, 0, 1, 1, 0, 1]]), (3, [[2, 1], [2, 1], [2, 2, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 2, 1, 1]]), (5, [[2, 4, 2, 1], [3, 2, 1, 3, 3, 4, 2, 2, 1], [4, 3, 2, 3, 1, 0, 1, 0, 2, 2, 3, 2, 4, 3, 1, 3, 0, 2, 0, 0, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 31 2 _ _ RowsP2.rowChecked31 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
      · exact factor1_6
      · exact factor1_7
    · refine ⟨by norm_num, ?_, certifyReduction 31 3 _ _ RowsP3.rowChecked31 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_1
      · exact factor2_2
    · refine ⟨by norm_num, ?_, certifyReduction 31 5 _ _ RowsP5.rowChecked31 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
  · decide

end ShiftedPascal.Order31
