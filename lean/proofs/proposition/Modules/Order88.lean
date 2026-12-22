import Factors4
import Factors64
import Factors65
import PackedAssembly
import RowsP2
import RowsP3
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order88

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1]).natDegree = deg [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1] := by
  exact certifiedToList 2 29 Factor190.F [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1] (by decide) (by decide) Factor190.certified
theorem factor1_3 : (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]).natDegree = deg [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1] := by
  exact certifiedToList 2 29 Factor11.F [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1] (by decide) (by decide) Factor11.certified
theorem factor1_4 : (asPoly 2 [1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1]).natDegree = deg [1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] := by
  exact certifiedToList 2 29 Factor191.F [1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] (by decide) (by decide) Factor191.certified
theorem product1 : factorsProduct 2 [[1, 1], [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1], [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1]] = RowsP2.row88 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1]) ∧ (asPoly 3 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 2, 0, 2, 2, 2, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 0, 2, 2, 2, 0, 0, 1]) ∧ (asPoly 3 [1, 2, 0, 2, 2, 2, 0, 0, 1]).natDegree = deg [1, 2, 0, 2, 2, 2, 0, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 0, 2, 2, 2, 0, 0, 1] (by decide)
theorem factor2_3 : (asPoly 3 [2, 1, 0, 0, 0, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 0, 0, 0, 1, 1, 1, 1]) ∧ (asPoly 3 [2, 1, 0, 0, 0, 1, 1, 1, 1]).natDegree = deg [2, 1, 0, 0, 0, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 0, 0, 0, 1, 1, 1, 1] (by decide)
theorem factor2_4 : (asPoly 3 [2, 1, 0, 2, 2, 2, 1, 0, 2, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 0, 2, 2, 2, 1, 0, 2, 0, 0, 1]) ∧ (asPoly 3 [2, 1, 0, 2, 2, 2, 1, 0, 2, 0, 0, 1]).natDegree = deg [2, 1, 0, 2, 2, 2, 1, 0, 2, 0, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 0, 2, 2, 2, 1, 0, 2, 0, 0, 1] (by decide)
theorem factor2_5 : (asPoly 3 [1, 2, 2, 1, 0, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 2, 2, 1, 1, 1, 2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 2, 1, 0, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 2, 2, 1, 1, 1, 2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1]) ∧ (asPoly 3 [1, 2, 2, 1, 0, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 2, 2, 1, 1, 1, 2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1]).natDegree = deg [1, 2, 2, 1, 0, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 2, 2, 1, 1, 1, 2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1] := by
  exact certifiedToList 3 60 Factor192.F [1, 2, 2, 1, 0, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 2, 2, 1, 1, 1, 2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1] (by decide) (by decide) Factor192.certified
theorem product2 : factorsProduct 3 [[1, 1], [1, 2, 0, 2, 2, 2, 0, 0, 1], [2, 1, 0, 0, 0, 1, 1, 1, 1], [2, 1, 0, 2, 2, 2, 1, 0, 2, 0, 0, 1], [1, 2, 2, 1, 0, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 2, 2, 1, 1, 1, 2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1]] = RowsP3.row88 := by
  decide

theorem factor3_1 : (asPoly 7 [6, 3, 1]).Monic ∧
    Irreducible (asPoly 7 [6, 3, 1]) ∧ (asPoly 7 [6, 3, 1]).natDegree = deg [6, 3, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [6, 3, 1] (by decide)
theorem factor3_2 : (asPoly 7 [3, 5, 0, 1, 6, 1, 6, 6, 1, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 5, 0, 1, 6, 1, 6, 6, 1, 1]) ∧ (asPoly 7 [3, 5, 0, 1, 6, 1, 6, 6, 1, 1]).natDegree = deg [3, 5, 0, 1, 6, 1, 6, 6, 1, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [3, 5, 0, 1, 6, 1, 6, 6, 1, 1] (by decide)
theorem factor3_3 : (asPoly 7 [6, 2, 0, 3, 5, 5, 1, 3, 6, 0, 1, 5, 3, 6, 2, 3, 5, 6, 6, 1, 3, 4, 3, 1, 2, 4, 0, 6, 2, 1]).Monic ∧
    Irreducible (asPoly 7 [6, 2, 0, 3, 5, 5, 1, 3, 6, 0, 1, 5, 3, 6, 2, 3, 5, 6, 6, 1, 3, 4, 3, 1, 2, 4, 0, 6, 2, 1]) ∧ (asPoly 7 [6, 2, 0, 3, 5, 5, 1, 3, 6, 0, 1, 5, 3, 6, 2, 3, 5, 6, 6, 1, 3, 4, 3, 1, 2, 4, 0, 6, 2, 1]).natDegree = deg [6, 2, 0, 3, 5, 5, 1, 3, 6, 0, 1, 5, 3, 6, 2, 3, 5, 6, 6, 1, 3, 4, 3, 1, 2, 4, 0, 6, 2, 1] := by
  exact certifiedToList 7 29 Factor193.F [6, 2, 0, 3, 5, 5, 1, 3, 6, 0, 1, 5, 3, 6, 2, 3, 5, 6, 6, 1, 3, 4, 3, 1, 2, 4, 0, 6, 2, 1] (by decide) (by decide) Factor193.certified
theorem factor3_4 : (asPoly 7 [2, 6, 2, 3, 4, 4, 2, 1, 5, 6, 4, 3, 0, 4, 5, 0, 4, 0, 2, 4, 6, 1, 4, 2, 2, 3, 3, 5, 1, 2, 2, 6, 6, 1, 6, 4, 1, 4, 1, 3, 1, 5, 0, 2, 3, 2, 1]).Monic ∧
    Irreducible (asPoly 7 [2, 6, 2, 3, 4, 4, 2, 1, 5, 6, 4, 3, 0, 4, 5, 0, 4, 0, 2, 4, 6, 1, 4, 2, 2, 3, 3, 5, 1, 2, 2, 6, 6, 1, 6, 4, 1, 4, 1, 3, 1, 5, 0, 2, 3, 2, 1]) ∧ (asPoly 7 [2, 6, 2, 3, 4, 4, 2, 1, 5, 6, 4, 3, 0, 4, 5, 0, 4, 0, 2, 4, 6, 1, 4, 2, 2, 3, 3, 5, 1, 2, 2, 6, 6, 1, 6, 4, 1, 4, 1, 3, 1, 5, 0, 2, 3, 2, 1]).natDegree = deg [2, 6, 2, 3, 4, 4, 2, 1, 5, 6, 4, 3, 0, 4, 5, 0, 4, 0, 2, 4, 6, 1, 4, 2, 2, 3, 3, 5, 1, 2, 2, 6, 6, 1, 6, 4, 1, 4, 1, 3, 1, 5, 0, 2, 3, 2, 1] := by
  exact certifiedToList 7 46 Factor194.F [2, 6, 2, 3, 4, 4, 2, 1, 5, 6, 4, 3, 0, 4, 5, 0, 4, 0, 2, 4, 6, 1, 4, 2, 2, 3, 3, 5, 1, 2, 2, 6, 6, 1, 6, 4, 1, 4, 1, 3, 1, 5, 0, 2, 3, 2, 1] (by decide) (by decide) Factor194.certified
theorem product3 : factorsProduct 7 [[6, 3, 1], [6, 3, 1], [3, 5, 0, 1, 6, 1, 6, 6, 1, 1], [6, 2, 0, 3, 5, 5, 1, 3, 6, 0, 1, 5, 3, 6, 2, 3, 5, 6, 6, 1, 3, 4, 3, 1, 2, 4, 0, 6, 2, 1], [2, 6, 2, 3, 4, 4, 2, 1, 5, 6, 4, 3, 0, 4, 5, 0, 4, 0, 2, 4, 6, 1, 4, 2, 2, 3, 3, 5, 1, 2, 2, 6, 6, 1, 6, 4, 1, 4, 1, 3, 1, 5, 0, 2, 3, 2, 1]] = RowsP7.row88 := by
  decide

theorem order : Irreducible (pascal ℚ 88).charpoly := by
  apply certifyOrderOfFactors 88 (by decide) [(2, [[1, 1], [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1], [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1]]), (3, [[1, 1], [1, 2, 0, 2, 2, 2, 0, 0, 1], [2, 1, 0, 0, 0, 1, 1, 1, 1], [2, 1, 0, 2, 2, 2, 1, 0, 2, 0, 0, 1], [1, 2, 2, 1, 0, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 2, 2, 1, 1, 1, 2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1]]), (7, [[6, 3, 1], [6, 3, 1], [3, 5, 0, 1, 6, 1, 6, 6, 1, 1], [6, 2, 0, 3, 5, 5, 1, 3, 6, 0, 1, 5, 3, 6, 2, 3, 5, 6, 6, 1, 3, 4, 3, 1, 2, 4, 0, 6, 2, 1], [2, 6, 2, 3, 4, 4, 2, 1, 5, 6, 4, 3, 0, 4, 5, 0, 4, 0, 2, 4, 6, 1, 4, 2, 2, 3, 3, 5, 1, 2, 2, 6, 6, 1, 6, 4, 1, 4, 1, 3, 1, 5, 0, 2, 3, 2, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 88 2 _ _ RowsP2.rowChecked88 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
    · refine ⟨by norm_num, ?_, certifyReduction 88 3 _ _ RowsP3.rowChecked88 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
    · refine ⟨by norm_num, ?_, certifyReduction 88 7 _ _ RowsP7.rowChecked88 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
  · decide

end ShiftedPascal.Order88
