import Factors29
import Factors30
import PackedAssembly
import RowsP2
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order59

theorem factor1_1 : (asPoly 2 [1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1]).natDegree = deg [1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 1]).natDegree = deg [1, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1]).natDegree = deg [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1] := by
  exact certifiedToList 2 24 Factor87.F [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1] (by decide) (by decide) Factor87.certified
theorem factor1_5 : (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1]).natDegree = deg [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1] := by
  exact certifiedToList 2 24 Factor88.F [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1] (by decide) (by decide) Factor88.certified
theorem product1 : factorsProduct 2 [[1, 1, 0, 1], [1, 0, 0, 1, 1], [1, 1, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1], [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1]] = RowsP2.row59 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1]) ∧ (asPoly 3 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 0, 2, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 2, 2, 1, 1]) ∧ (asPoly 3 [1, 0, 2, 2, 1, 1]).natDegree = deg [1, 0, 2, 2, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 2, 2, 1, 1] (by decide)
theorem factor2_3 : (asPoly 3 [2, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1]) ∧ (asPoly 3 [2, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1]).natDegree = deg [2, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1] (by decide)
theorem factor2_4 : (asPoly 3 [1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 1, 0, 0, 0, 2, 2, 0, 2, 1, 2, 0, 2, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 1, 0, 0, 2, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 1, 0, 0, 0, 2, 2, 0, 2, 1, 2, 0, 2, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 1, 0, 0, 2, 0, 0, 0, 1]) ∧ (asPoly 3 [1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 1, 0, 0, 0, 2, 2, 0, 2, 1, 2, 0, 2, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 1, 0, 0, 2, 0, 0, 0, 1]).natDegree = deg [1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 1, 0, 0, 0, 2, 2, 0, 2, 1, 2, 0, 2, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 1, 0, 0, 2, 0, 0, 0, 1] := by
  exact certifiedToList 3 42 Factor89.F [1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 1, 0, 0, 0, 2, 2, 0, 2, 1, 2, 0, 2, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 1, 0, 0, 2, 0, 0, 0, 1] (by decide) (by decide) Factor89.certified
theorem product2 : factorsProduct 3 [[1, 1], [1, 1], [1, 0, 2, 2, 1, 1], [2, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1], [1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 1, 0, 0, 0, 2, 2, 0, 2, 1, 2, 0, 2, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 1, 0, 0, 2, 0, 0, 0, 1]] = RowsP3.row59 := by
  decide

theorem factor3_1 : (asPoly 5 [3, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 1]) ∧ (asPoly 5 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 1] (by decide)
theorem factor3_2 : (asPoly 5 [3, 3, 2, 3, 4, 0, 1, 1, 3, 4, 0, 2, 1, 3, 4, 0, 0, 0, 0, 2, 1, 3, 4, 2, 1, 2, 4, 1, 3, 4, 0, 2, 1, 3, 4, 4, 2, 1, 3, 3, 4, 2, 1, 3, 4, 2, 1, 3, 4, 2, 4, 4, 2, 1, 3, 3, 4, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 3, 2, 3, 4, 0, 1, 1, 3, 4, 0, 2, 1, 3, 4, 0, 0, 0, 0, 2, 1, 3, 4, 2, 1, 2, 4, 1, 3, 4, 0, 2, 1, 3, 4, 4, 2, 1, 3, 3, 4, 2, 1, 3, 4, 2, 1, 3, 4, 2, 4, 4, 2, 1, 3, 3, 4, 2, 1]) ∧ (asPoly 5 [3, 3, 2, 3, 4, 0, 1, 1, 3, 4, 0, 2, 1, 3, 4, 0, 0, 0, 0, 2, 1, 3, 4, 2, 1, 2, 4, 1, 3, 4, 0, 2, 1, 3, 4, 4, 2, 1, 3, 3, 4, 2, 1, 3, 4, 2, 1, 3, 4, 2, 4, 4, 2, 1, 3, 3, 4, 2, 1]).natDegree = deg [3, 3, 2, 3, 4, 0, 1, 1, 3, 4, 0, 2, 1, 3, 4, 0, 0, 0, 0, 2, 1, 3, 4, 2, 1, 2, 4, 1, 3, 4, 0, 2, 1, 3, 4, 4, 2, 1, 3, 3, 4, 2, 1, 3, 4, 2, 1, 3, 4, 2, 4, 4, 2, 1, 3, 3, 4, 2, 1] := by
  exact certifiedToList 5 58 Factor90.F [3, 3, 2, 3, 4, 0, 1, 1, 3, 4, 0, 2, 1, 3, 4, 0, 0, 0, 0, 2, 1, 3, 4, 2, 1, 2, 4, 1, 3, 4, 0, 2, 1, 3, 4, 4, 2, 1, 3, 3, 4, 2, 1, 3, 4, 2, 1, 3, 4, 2, 4, 4, 2, 1, 3, 3, 4, 2, 1] (by decide) (by decide) Factor90.certified
theorem product3 : factorsProduct 5 [[3, 1], [3, 3, 2, 3, 4, 0, 1, 1, 3, 4, 0, 2, 1, 3, 4, 0, 0, 0, 0, 2, 1, 3, 4, 2, 1, 2, 4, 1, 3, 4, 0, 2, 1, 3, 4, 4, 2, 1, 3, 3, 4, 2, 1, 3, 4, 2, 1, 3, 4, 2, 4, 4, 2, 1, 3, 3, 4, 2, 1]] = RowsP5.row59 := by
  decide

theorem order : Irreducible (pascal ℚ 59).charpoly := by
  apply certifyOrderOfFactors 59 (by decide) [(2, [[1, 1, 0, 1], [1, 0, 0, 1, 1], [1, 1, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1], [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1]]), (3, [[1, 1], [1, 1], [1, 0, 2, 2, 1, 1], [2, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1], [1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 1, 0, 0, 0, 2, 2, 0, 2, 1, 2, 0, 2, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 1, 0, 0, 2, 0, 0, 0, 1]]), (5, [[3, 1], [3, 3, 2, 3, 4, 0, 1, 1, 3, 4, 0, 2, 1, 3, 4, 0, 0, 0, 0, 2, 1, 3, 4, 2, 1, 2, 4, 1, 3, 4, 0, 2, 1, 3, 4, 4, 2, 1, 3, 3, 4, 2, 1, 3, 4, 2, 1, 3, 4, 2, 4, 4, 2, 1, 3, 3, 4, 2, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 59 2 _ _ RowsP2.rowChecked59 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
    · refine ⟨by norm_num, ?_, certifyReduction 59 3 _ _ RowsP3.rowChecked59 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
    · refine ⟨by norm_num, ?_, certifyReduction 59 5 _ _ RowsP5.rowChecked59 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
  · decide

end ShiftedPascal.Order59
