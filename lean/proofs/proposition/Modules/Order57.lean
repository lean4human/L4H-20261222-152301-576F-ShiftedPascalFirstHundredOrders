import Factors26
import Factors27
import PackedAssembly
import RowsP2
import RowsP3
import RowsP5
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order57

theorem factor1_1 : (asPoly 2 [1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1]) ∧ (asPoly 2 [1, 1, 1]).natDegree = deg [1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1]).natDegree = deg [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1] := by
  exact certifiedToList 2 44 Factor77.F [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1] (by decide) (by decide) Factor77.certified
theorem product1 : factorsProduct 2 [[1, 1, 1], [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1], [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1]] = RowsP2.row57 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1]) ∧ (asPoly 3 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1]) ∧ (asPoly 3 [2, 1, 1]).natDegree = deg [2, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 1] (by decide)
theorem factor2_3 : (asPoly 3 [2, 0, 1, 1, 0, 0, 2, 0, 2, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 1, 1, 0, 0, 2, 0, 2, 0, 1, 1, 1]) ∧ (asPoly 3 [2, 0, 1, 1, 0, 0, 2, 0, 2, 0, 1, 1, 1]).natDegree = deg [2, 0, 1, 1, 0, 0, 2, 0, 2, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 0, 1, 1, 0, 0, 2, 0, 2, 0, 1, 1, 1] (by decide)
theorem factor2_4 : (asPoly 3 [1, 0, 0, 0, 1, 1, 0, 1, 2, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 1, 2, 1, 2, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 0, 0, 1, 1, 0, 1, 2, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 1, 2, 1, 2, 2, 2, 1]) ∧ (asPoly 3 [1, 0, 0, 0, 1, 1, 0, 1, 2, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 1, 2, 1, 2, 2, 2, 1]).natDegree = deg [1, 0, 0, 0, 1, 1, 0, 1, 2, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 1, 2, 1, 2, 2, 2, 1] := by
  exact certifiedToList 3 39 Factor78.F [1, 0, 0, 0, 1, 1, 0, 1, 2, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 1, 2, 1, 2, 2, 2, 1] (by decide) (by decide) Factor78.certified
theorem product2 : factorsProduct 3 [[2, 1], [2, 1], [2, 1, 1], [2, 1, 1], [2, 0, 1, 1, 0, 0, 2, 0, 2, 0, 1, 1, 1], [1, 0, 0, 0, 1, 1, 0, 1, 2, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 1, 2, 1, 2, 2, 2, 1]] = RowsP3.row57 := by
  decide

theorem factor3_1 : (asPoly 5 [3, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 1]) ∧ (asPoly 5 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 1] (by decide)
theorem factor3_2 : (asPoly 5 [4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 1]) ∧ (asPoly 5 [4, 1]).natDegree = deg [4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 1] (by decide)
theorem factor3_3 : (asPoly 5 [2, 0, 2, 4, 2, 3, 2, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 0, 2, 4, 2, 3, 2, 2, 0, 1]) ∧ (asPoly 5 [2, 0, 2, 4, 2, 3, 2, 2, 0, 1]).natDegree = deg [2, 0, 2, 4, 2, 3, 2, 2, 0, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 0, 2, 4, 2, 3, 2, 2, 0, 1] (by decide)
theorem factor3_4 : (asPoly 5 [2, 4, 4, 4, 0, 3, 0, 2, 2, 1, 3, 1, 0, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 4, 4, 4, 0, 3, 0, 2, 2, 1, 3, 1, 0, 4, 1]) ∧ (asPoly 5 [2, 4, 4, 4, 0, 3, 0, 2, 2, 1, 3, 1, 0, 4, 1]).natDegree = deg [2, 4, 4, 4, 0, 3, 0, 2, 2, 1, 3, 1, 0, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 4, 4, 4, 0, 3, 0, 2, 2, 1, 3, 1, 0, 4, 1] (by decide)
theorem factor3_5 : (asPoly 5 [3, 3, 2, 0, 3, 0, 3, 0, 1, 1, 1, 3, 3, 2, 3, 0, 2, 1, 3, 0, 1, 0, 4, 2, 4, 1, 1, 4, 0, 2, 3, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 3, 2, 0, 3, 0, 3, 0, 1, 1, 1, 3, 3, 2, 3, 0, 2, 1, 3, 0, 1, 0, 4, 2, 4, 1, 1, 4, 0, 2, 3, 1, 1]) ∧ (asPoly 5 [3, 3, 2, 0, 3, 0, 3, 0, 1, 1, 1, 3, 3, 2, 3, 0, 2, 1, 3, 0, 1, 0, 4, 2, 4, 1, 1, 4, 0, 2, 3, 1, 1]).natDegree = deg [3, 3, 2, 0, 3, 0, 3, 0, 1, 1, 1, 3, 3, 2, 3, 0, 2, 1, 3, 0, 1, 0, 4, 2, 4, 1, 1, 4, 0, 2, 3, 1, 1] := by
  exact certifiedToList 5 32 Factor79.F [3, 3, 2, 0, 3, 0, 3, 0, 1, 1, 1, 3, 3, 2, 3, 0, 2, 1, 3, 0, 1, 0, 4, 2, 4, 1, 1, 4, 0, 2, 3, 1, 1] (by decide) (by decide) Factor79.certified
theorem product3 : factorsProduct 5 [[3, 1], [4, 1], [2, 0, 2, 4, 2, 3, 2, 2, 0, 1], [2, 4, 4, 4, 0, 3, 0, 2, 2, 1, 3, 1, 0, 4, 1], [3, 3, 2, 0, 3, 0, 3, 0, 1, 1, 1, 3, 3, 2, 3, 0, 2, 1, 3, 0, 1, 0, 4, 2, 4, 1, 1, 4, 0, 2, 3, 1, 1]] = RowsP5.row57 := by
  decide

theorem factor4_1 : (asPoly 7 [2, 3, 5, 2, 6, 0, 1, 2, 6, 2, 1, 3, 1, 5, 4, 1]).Monic ∧
    Irreducible (asPoly 7 [2, 3, 5, 2, 6, 0, 1, 2, 6, 2, 1, 3, 1, 5, 4, 1]) ∧ (asPoly 7 [2, 3, 5, 2, 6, 0, 1, 2, 6, 2, 1, 3, 1, 5, 4, 1]).natDegree = deg [2, 3, 5, 2, 6, 0, 1, 2, 6, 2, 1, 3, 1, 5, 4, 1] := by
  exact certifiedToList 7 15 Factor80.F [2, 3, 5, 2, 6, 0, 1, 2, 6, 2, 1, 3, 1, 5, 4, 1] (by decide) (by decide) Factor80.certified
theorem factor4_2 : (asPoly 7 [3, 6, 5, 3, 3, 0, 1, 6, 1, 5, 3, 6, 6, 5, 0, 4, 3, 5, 0, 2, 1, 4, 4, 4, 2, 3, 2, 4, 0, 4, 2, 6, 1, 1, 5, 0, 4, 0, 1, 6, 1, 2, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 6, 5, 3, 3, 0, 1, 6, 1, 5, 3, 6, 6, 5, 0, 4, 3, 5, 0, 2, 1, 4, 4, 4, 2, 3, 2, 4, 0, 4, 2, 6, 1, 1, 5, 0, 4, 0, 1, 6, 1, 2, 1]) ∧ (asPoly 7 [3, 6, 5, 3, 3, 0, 1, 6, 1, 5, 3, 6, 6, 5, 0, 4, 3, 5, 0, 2, 1, 4, 4, 4, 2, 3, 2, 4, 0, 4, 2, 6, 1, 1, 5, 0, 4, 0, 1, 6, 1, 2, 1]).natDegree = deg [3, 6, 5, 3, 3, 0, 1, 6, 1, 5, 3, 6, 6, 5, 0, 4, 3, 5, 0, 2, 1, 4, 4, 4, 2, 3, 2, 4, 0, 4, 2, 6, 1, 1, 5, 0, 4, 0, 1, 6, 1, 2, 1] := by
  exact certifiedToList 7 42 Factor81.F [3, 6, 5, 3, 3, 0, 1, 6, 1, 5, 3, 6, 6, 5, 0, 4, 3, 5, 0, 2, 1, 4, 4, 4, 2, 3, 2, 4, 0, 4, 2, 6, 1, 1, 5, 0, 4, 0, 1, 6, 1, 2, 1] (by decide) (by decide) Factor81.certified
theorem product4 : factorsProduct 7 [[2, 3, 5, 2, 6, 0, 1, 2, 6, 2, 1, 3, 1, 5, 4, 1], [3, 6, 5, 3, 3, 0, 1, 6, 1, 5, 3, 6, 6, 5, 0, 4, 3, 5, 0, 2, 1, 4, 4, 4, 2, 3, 2, 4, 0, 4, 2, 6, 1, 1, 5, 0, 4, 0, 1, 6, 1, 2, 1]] = RowsP7.row57 := by
  decide

theorem order : Irreducible (pascal ℚ 57).charpoly := by
  apply certifyOrderOfFactors 57 (by decide) [(2, [[1, 1, 1], [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1], [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1]]), (3, [[2, 1], [2, 1], [2, 1, 1], [2, 1, 1], [2, 0, 1, 1, 0, 0, 2, 0, 2, 0, 1, 1, 1], [1, 0, 0, 0, 1, 1, 0, 1, 2, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 1, 2, 1, 2, 2, 2, 1]]), (5, [[3, 1], [4, 1], [2, 0, 2, 4, 2, 3, 2, 2, 0, 1], [2, 4, 4, 4, 0, 3, 0, 2, 2, 1, 3, 1, 0, 4, 1], [3, 3, 2, 0, 3, 0, 3, 0, 1, 1, 1, 3, 3, 2, 3, 0, 2, 1, 3, 0, 1, 0, 4, 2, 4, 1, 1, 4, 0, 2, 3, 1, 1]]), (7, [[2, 3, 5, 2, 6, 0, 1, 2, 6, 2, 1, 3, 1, 5, 4, 1], [3, 6, 5, 3, 3, 0, 1, 6, 1, 5, 3, 6, 6, 5, 0, 4, 3, 5, 0, 2, 1, 4, 4, 4, 2, 3, 2, 4, 0, 4, 2, 6, 1, 1, 5, 0, 4, 0, 1, 6, 1, 2, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 57 2 _ _ RowsP2.rowChecked57 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
    · refine ⟨by norm_num, ?_, certifyReduction 57 3 _ _ RowsP3.rowChecked57 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_1
      · exact factor2_2
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
    · refine ⟨by norm_num, ?_, certifyReduction 57 5 _ _ RowsP5.rowChecked57 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
      · exact factor3_5
    · refine ⟨by norm_num, ?_, certifyReduction 57 7 _ _ RowsP7.rowChecked57 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
  · decide

end ShiftedPascal.Order57
