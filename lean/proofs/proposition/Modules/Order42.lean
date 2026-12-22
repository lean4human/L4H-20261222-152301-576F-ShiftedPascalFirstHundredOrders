import Factors12
import PackedAssembly
import RowsP2
import RowsP3
import RowsP5
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order42

theorem factor1_1 : (asPoly 2 [1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1]) ∧ (asPoly 2 [1, 1, 1]).natDegree = deg [1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1]).natDegree = deg [1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 1]).natDegree = deg [1, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 0, 1, 1, 1, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1, 1, 0, 0, 0, 1]) ∧ (asPoly 2 [1, 0, 1, 1, 1, 0, 0, 0, 1]).natDegree = deg [1, 0, 1, 1, 1, 0, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1, 1, 0, 0, 0, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 1, 0, 1, 0, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 1, 0, 0, 1]).natDegree = deg [1, 1, 0, 1, 0, 1, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 0, 1, 0, 0, 1] (by decide)
theorem factor1_6 : (asPoly 2 [1, 1, 1, 1, 1, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 1, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 1, 0, 1, 0, 1]).natDegree = deg [1, 1, 1, 1, 1, 0, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 1, 1, 0, 1, 0, 1] (by decide)
theorem factor1_7 : (asPoly 2 [1, 1, 1, 0, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 1, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 1, 1, 1, 0, 1]).natDegree = deg [1, 1, 1, 0, 1, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 0, 1, 1, 1, 0, 1] (by decide)
theorem product1 : factorsProduct 2 [[1, 1, 1], [1, 0, 0, 1, 1], [1, 1, 1, 1, 1], [1, 0, 1, 1, 1, 0, 0, 0, 1], [1, 1, 0, 1, 0, 1, 0, 0, 1], [1, 1, 1, 1, 1, 0, 1, 0, 1], [1, 1, 1, 0, 1, 1, 1, 0, 1]] = RowsP2.row42 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1]) ∧ (asPoly 3 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 1]) ∧ (asPoly 3 [1, 0, 1]).natDegree = deg [1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 1] (by decide)
theorem factor2_3 : (asPoly 3 [2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1]) ∧ (asPoly 3 [2, 2, 1]).natDegree = deg [2, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 1] (by decide)
theorem factor2_4 : (asPoly 3 [2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 0, 1, 1]) ∧ (asPoly 3 [2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 0, 1, 1]).natDegree = deg [2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 0, 1, 1] (by decide)
theorem factor2_5 : (asPoly 3 [1, 0, 2, 2, 1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 0, 1, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 2, 2, 1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 0, 1, 2, 1]) ∧ (asPoly 3 [1, 0, 2, 2, 1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 0, 1, 2, 1]).natDegree = deg [1, 0, 2, 2, 1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 0, 1, 2, 1] := by
  exact certifiedToList 3 24 Factor34.F [1, 0, 2, 2, 1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 0, 1, 2, 1] (by decide) (by decide) Factor34.certified
theorem product2 : factorsProduct 3 [[1, 1], [1, 0, 1], [2, 2, 1], [2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 0, 1, 1], [1, 0, 2, 2, 1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 0, 1, 2, 1]] = RowsP3.row42 := by
  decide

theorem factor3_1 : (asPoly 5 [1, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 1]) ∧ (asPoly 5 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 1] (by decide)
theorem factor3_2 : (asPoly 5 [1, 1, 4, 3, 1, 4, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 1, 4, 3, 1, 4, 2, 1]) ∧ (asPoly 5 [1, 1, 4, 3, 1, 4, 2, 1]).natDegree = deg [1, 1, 4, 3, 1, 4, 2, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 1, 4, 3, 1, 4, 2, 1] (by decide)
theorem factor3_3 : (asPoly 5 [4, 1, 1, 0, 4, 2, 2, 2, 2, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 1, 1, 0, 4, 2, 2, 2, 2, 1, 1, 1]) ∧ (asPoly 5 [4, 1, 1, 0, 4, 2, 2, 2, 2, 1, 1, 1]).natDegree = deg [4, 1, 1, 0, 4, 2, 2, 2, 2, 1, 1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 1, 1, 0, 4, 2, 2, 2, 2, 1, 1, 1] (by decide)
theorem factor3_4 : (asPoly 5 [4, 4, 2, 0, 4, 3, 3, 2, 2, 3, 0, 4, 3, 0, 4, 4, 2, 0, 3, 0, 3, 4, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 4, 2, 0, 4, 3, 3, 2, 2, 3, 0, 4, 3, 0, 4, 4, 2, 0, 3, 0, 3, 4, 3, 1]) ∧ (asPoly 5 [4, 4, 2, 0, 4, 3, 3, 2, 2, 3, 0, 4, 3, 0, 4, 4, 2, 0, 3, 0, 3, 4, 3, 1]).natDegree = deg [4, 4, 2, 0, 4, 3, 3, 2, 2, 3, 0, 4, 3, 0, 4, 4, 2, 0, 3, 0, 3, 4, 3, 1] := by
  exact certifiedToList 5 23 Factor35.F [4, 4, 2, 0, 4, 3, 3, 2, 2, 3, 0, 4, 3, 0, 4, 4, 2, 0, 3, 0, 3, 4, 3, 1] (by decide) (by decide) Factor35.certified
theorem product3 : factorsProduct 5 [[1, 1], [1, 1, 4, 3, 1, 4, 2, 1], [4, 1, 1, 0, 4, 2, 2, 2, 2, 1, 1, 1], [4, 4, 2, 0, 4, 3, 3, 2, 2, 3, 0, 4, 3, 0, 4, 4, 2, 0, 3, 0, 3, 4, 3, 1]] = RowsP5.row42 := by
  decide

theorem factor4_1 : (asPoly 7 [3, 2, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 2, 0, 0, 1]) ∧ (asPoly 7 [3, 2, 0, 0, 1]).natDegree = deg [3, 2, 0, 0, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [3, 2, 0, 0, 1] (by decide)
theorem factor4_2 : (asPoly 7 [4, 5, 1, 3, 0, 4, 1]).Monic ∧
    Irreducible (asPoly 7 [4, 5, 1, 3, 0, 4, 1]) ∧ (asPoly 7 [4, 5, 1, 3, 0, 4, 1]).natDegree = deg [4, 5, 1, 3, 0, 4, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [4, 5, 1, 3, 0, 4, 1] (by decide)
theorem factor4_3 : (asPoly 7 [3, 3, 5, 6, 0, 2, 5, 0, 4, 2, 6, 5, 6, 5, 6, 6, 1, 4, 2, 1, 3, 2, 0, 2, 4, 2, 1, 5, 4, 1, 2, 3, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 3, 5, 6, 0, 2, 5, 0, 4, 2, 6, 5, 6, 5, 6, 6, 1, 4, 2, 1, 3, 2, 0, 2, 4, 2, 1, 5, 4, 1, 2, 3, 1]) ∧ (asPoly 7 [3, 3, 5, 6, 0, 2, 5, 0, 4, 2, 6, 5, 6, 5, 6, 6, 1, 4, 2, 1, 3, 2, 0, 2, 4, 2, 1, 5, 4, 1, 2, 3, 1]).natDegree = deg [3, 3, 5, 6, 0, 2, 5, 0, 4, 2, 6, 5, 6, 5, 6, 6, 1, 4, 2, 1, 3, 2, 0, 2, 4, 2, 1, 5, 4, 1, 2, 3, 1] := by
  exact certifiedToList 7 32 Factor36.F [3, 3, 5, 6, 0, 2, 5, 0, 4, 2, 6, 5, 6, 5, 6, 6, 1, 4, 2, 1, 3, 2, 0, 2, 4, 2, 1, 5, 4, 1, 2, 3, 1] (by decide) (by decide) Factor36.certified
theorem product4 : factorsProduct 7 [[3, 2, 0, 0, 1], [4, 5, 1, 3, 0, 4, 1], [3, 3, 5, 6, 0, 2, 5, 0, 4, 2, 6, 5, 6, 5, 6, 6, 1, 4, 2, 1, 3, 2, 0, 2, 4, 2, 1, 5, 4, 1, 2, 3, 1]] = RowsP7.row42 := by
  decide

theorem order : Irreducible (pascal ℚ 42).charpoly := by
  apply certifyOrderOfFactors 42 (by decide) [(2, [[1, 1, 1], [1, 0, 0, 1, 1], [1, 1, 1, 1, 1], [1, 0, 1, 1, 1, 0, 0, 0, 1], [1, 1, 0, 1, 0, 1, 0, 0, 1], [1, 1, 1, 1, 1, 0, 1, 0, 1], [1, 1, 1, 0, 1, 1, 1, 0, 1]]), (3, [[1, 1], [1, 0, 1], [2, 2, 1], [2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 0, 1, 1], [1, 0, 2, 2, 1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 0, 1, 2, 1]]), (5, [[1, 1], [1, 1, 4, 3, 1, 4, 2, 1], [4, 1, 1, 0, 4, 2, 2, 2, 2, 1, 1, 1], [4, 4, 2, 0, 4, 3, 3, 2, 2, 3, 0, 4, 3, 0, 4, 4, 2, 0, 3, 0, 3, 4, 3, 1]]), (7, [[3, 2, 0, 0, 1], [4, 5, 1, 3, 0, 4, 1], [3, 3, 5, 6, 0, 2, 5, 0, 4, 2, 6, 5, 6, 5, 6, 6, 1, 4, 2, 1, 3, 2, 0, 2, 4, 2, 1, 5, 4, 1, 2, 3, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 42 2 _ _ RowsP2.rowChecked42 product1⟩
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
    · refine ⟨by norm_num, ?_, certifyReduction 42 3 _ _ RowsP3.rowChecked42 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
    · refine ⟨by norm_num, ?_, certifyReduction 42 5 _ _ RowsP5.rowChecked42 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
    · refine ⟨by norm_num, ?_, certifyReduction 42 7 _ _ RowsP7.rowChecked42 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
  · decide

end ShiftedPascal.Order42
