import Factors2
import PackedAssembly
import RowsP2
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order25

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1]).natDegree = deg [1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 1]).natDegree = deg [1, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1]).natDegree = deg [1, 1, 0, 0, 0, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 0, 0, 1, 1, 0, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 0, 0, 0, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 1, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 1, 1, 1, 0, 1]).natDegree = deg [1, 0, 0, 0, 1, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 0, 1, 1, 1, 0, 1] (by decide)
theorem product1 : factorsProduct 2 [[1, 1], [1, 0, 0, 1, 1], [1, 1, 1, 1, 1], [1, 1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1, 0, 1]] = RowsP2.row25 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 1, 2, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 2, 0, 0, 1]) ∧ (asPoly 3 [1, 1, 2, 0, 0, 1]).natDegree = deg [1, 1, 2, 0, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 2, 0, 0, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 2, 0, 2, 1, 1, 0, 2, 2, 2, 2, 0, 0, 1, 0, 2, 1, 1, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 0, 2, 1, 1, 0, 2, 2, 2, 2, 0, 0, 1, 0, 2, 1, 1, 2, 2, 1]) ∧ (asPoly 3 [2, 2, 0, 2, 1, 1, 0, 2, 2, 2, 2, 0, 0, 1, 0, 2, 1, 1, 2, 2, 1]).natDegree = deg [2, 2, 0, 2, 1, 1, 0, 2, 2, 2, 2, 0, 0, 1, 0, 2, 1, 1, 2, 2, 1] := by
  exact certifiedToList 3 20 Factor5.F [2, 2, 0, 2, 1, 1, 0, 2, 2, 2, 2, 0, 0, 1, 0, 2, 1, 1, 2, 2, 1] (by decide) (by decide) Factor5.certified
theorem product2 : factorsProduct 3 [[1, 1, 2, 0, 0, 1], [2, 2, 0, 2, 1, 1, 0, 2, 2, 2, 2, 0, 0, 1, 0, 2, 1, 1, 2, 2, 1]] = RowsP3.row25 := by
  decide

theorem factor3_1 : (asPoly 5 [3, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 1]) ∧ (asPoly 5 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 1] (by decide)
theorem factor3_2 : (asPoly 5 [3, 0, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 0, 4, 1]) ∧ (asPoly 5 [3, 0, 4, 1]).natDegree = deg [3, 0, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 0, 4, 1] (by decide)
theorem factor3_3 : (asPoly 5 [4, 0, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 0, 4, 1]) ∧ (asPoly 5 [4, 0, 4, 1]).natDegree = deg [4, 0, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 0, 4, 1] (by decide)
theorem factor3_4 : (asPoly 5 [1, 1, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 1, 4, 1]) ∧ (asPoly 5 [1, 1, 4, 1]).natDegree = deg [1, 1, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 1, 4, 1] (by decide)
theorem factor3_5 : (asPoly 5 [2, 1, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 1, 4, 1]) ∧ (asPoly 5 [2, 1, 4, 1]).natDegree = deg [2, 1, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 1, 4, 1] (by decide)
theorem factor3_6 : (asPoly 5 [1, 3, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 3, 4, 1]) ∧ (asPoly 5 [1, 3, 4, 1]).natDegree = deg [1, 3, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 3, 4, 1] (by decide)
theorem factor3_7 : (asPoly 5 [4, 3, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 3, 4, 1]) ∧ (asPoly 5 [4, 3, 4, 1]).natDegree = deg [4, 3, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 3, 4, 1] (by decide)
theorem factor3_8 : (asPoly 5 [2, 4, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 4, 4, 1]) ∧ (asPoly 5 [2, 4, 4, 1]).natDegree = deg [2, 4, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 4, 4, 1] (by decide)
theorem factor3_9 : (asPoly 5 [4, 4, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 4, 4, 1]) ∧ (asPoly 5 [4, 4, 4, 1]).natDegree = deg [4, 4, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 4, 4, 1] (by decide)
theorem product3 : factorsProduct 5 [[3, 1], [3, 0, 4, 1], [4, 0, 4, 1], [1, 1, 4, 1], [2, 1, 4, 1], [1, 3, 4, 1], [4, 3, 4, 1], [2, 4, 4, 1], [4, 4, 4, 1]] = RowsP5.row25 := by
  decide

theorem order : Irreducible (pascal ℚ 25).charpoly := by
  apply certifyOrderOfFactors 25 (by decide) [(2, [[1, 1], [1, 0, 0, 1, 1], [1, 1, 1, 1, 1], [1, 1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1, 0, 1]]), (3, [[1, 1, 2, 0, 0, 1], [2, 2, 0, 2, 1, 1, 0, 2, 2, 2, 2, 0, 0, 1, 0, 2, 1, 1, 2, 2, 1]]), (5, [[3, 1], [3, 0, 4, 1], [4, 0, 4, 1], [1, 1, 4, 1], [2, 1, 4, 1], [1, 3, 4, 1], [4, 3, 4, 1], [2, 4, 4, 1], [4, 4, 4, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 25 2 _ _ RowsP2.rowChecked25 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
    · refine ⟨by norm_num, ?_, certifyReduction 25 3 _ _ RowsP3.rowChecked25 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
    · refine ⟨by norm_num, ?_, certifyReduction 25 5 _ _ RowsP5.rowChecked25 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
      · exact factor3_5
      · exact factor3_6
      · exact factor3_7
      · exact factor3_8
      · exact factor3_9
  · decide

end ShiftedPascal.Order25
