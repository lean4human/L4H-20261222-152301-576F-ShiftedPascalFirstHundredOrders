import Factors70
import Factors71
import PackedAssembly
import RowsP2
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order93

theorem factor1_1 : (asPoly 2 [1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1]).natDegree = deg [1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 1]).natDegree = deg [1, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 1]).natDegree = deg [1, 1, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1]).natDegree = deg [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1] := by
  exact certifiedToList 2 40 Factor209.F [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1] (by decide) (by decide) Factor209.certified
theorem factor1_5 : (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1]).natDegree = deg [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1] := by
  exact certifiedToList 2 40 Factor210.F [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1] (by decide) (by decide) Factor210.certified
theorem product1 : factorsProduct 2 [[1, 0, 0, 1, 1], [1, 1, 1, 1, 1], [1, 1, 0, 1, 1, 1], [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1], [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1]] = RowsP2.row93 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 1, 1]) ∧ (asPoly 3 [1, 2, 1, 1]).natDegree = deg [1, 2, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 0, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 0, 2, 1]) ∧ (asPoly 3 [2, 0, 0, 2, 1]).natDegree = deg [2, 0, 0, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 0, 0, 2, 1] (by decide)
theorem factor2_3 : (asPoly 3 [1, 2, 0, 2, 2, 0, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 0, 2, 2, 0, 0, 2, 1]) ∧ (asPoly 3 [1, 2, 0, 2, 2, 0, 0, 2, 1]).natDegree = deg [1, 2, 0, 2, 2, 0, 0, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 0, 2, 2, 0, 0, 2, 1] (by decide)
theorem factor2_4 : (asPoly 3 [1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1, 2, 2, 0, 0, 1, 2, 1, 1, 0, 0, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1, 2, 2, 0, 0, 1, 2, 1, 1, 0, 0, 2, 0, 1]) ∧ (asPoly 3 [1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1, 2, 2, 0, 0, 1, 2, 1, 1, 0, 0, 2, 0, 1]).natDegree = deg [1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1, 2, 2, 0, 0, 1, 2, 1, 1, 0, 0, 2, 0, 1] := by
  exact certifiedToList 3 34 Factor211.F [1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1, 2, 2, 0, 0, 1, 2, 1, 1, 0, 0, 2, 0, 1] (by decide) (by decide) Factor211.certified
theorem factor2_5 : (asPoly 3 [1, 0, 0, 2, 1, 2, 1, 1, 2, 1, 2, 2, 0, 2, 1, 2, 1, 2, 2, 0, 2, 2, 2, 1, 1, 2, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 2, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 0, 2, 1, 2, 1, 1, 2, 1, 2, 2, 0, 2, 1, 2, 1, 2, 2, 0, 2, 2, 2, 1, 1, 2, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 2, 2, 1, 1]) ∧ (asPoly 3 [1, 0, 0, 2, 1, 2, 1, 1, 2, 1, 2, 2, 0, 2, 1, 2, 1, 2, 2, 0, 2, 2, 2, 1, 1, 2, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 2, 2, 1, 1]).natDegree = deg [1, 0, 0, 2, 1, 2, 1, 1, 2, 1, 2, 2, 0, 2, 1, 2, 1, 2, 2, 0, 2, 2, 2, 1, 1, 2, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 2, 2, 1, 1] := by
  exact certifiedToList 3 44 Factor212.F [1, 0, 0, 2, 1, 2, 1, 1, 2, 1, 2, 2, 0, 2, 1, 2, 1, 2, 2, 0, 2, 2, 2, 1, 1, 2, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 2, 2, 1, 1] (by decide) (by decide) Factor212.certified
theorem product2 : factorsProduct 3 [[1, 2, 1, 1], [2, 0, 0, 2, 1], [1, 2, 0, 2, 2, 0, 0, 2, 1], [1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1, 2, 2, 0, 0, 1, 2, 1, 1, 0, 0, 2, 0, 1], [1, 0, 0, 2, 1, 2, 1, 1, 2, 1, 2, 2, 0, 2, 1, 2, 1, 2, 2, 0, 2, 2, 2, 1, 1, 2, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 2, 2, 1, 1]] = RowsP3.row93 := by
  decide

theorem factor3_1 : (asPoly 5 [3, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 1]) ∧ (asPoly 5 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 1] (by decide)
theorem factor3_2 : (asPoly 5 [4, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 2, 1]) ∧ (asPoly 5 [4, 2, 1]).natDegree = deg [4, 2, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 2, 1] (by decide)
theorem factor3_3 : (asPoly 5 [2, 3, 0, 4, 1, 4, 3, 2, 3, 2, 1, 2, 1, 0, 4, 2, 0, 3, 4, 0, 1, 3, 0, 2, 1, 2, 4, 2, 4, 0, 2, 2, 3, 1, 4, 1, 2, 3, 2, 4, 1, 4, 3, 2, 3, 1, 4, 1, 2, 3, 4, 0, 3, 1, 0, 1, 2, 0, 2, 4, 0, 4, 3, 0, 3, 1, 0, 1, 2, 1, 3, 2, 3, 0, 4, 4, 1, 1, 3, 2, 0, 3, 4, 0, 1, 1, 0, 2, 2, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 3, 0, 4, 1, 4, 3, 2, 3, 2, 1, 2, 1, 0, 4, 2, 0, 3, 4, 0, 1, 3, 0, 2, 1, 2, 4, 2, 4, 0, 2, 2, 3, 1, 4, 1, 2, 3, 2, 4, 1, 4, 3, 2, 3, 1, 4, 1, 2, 3, 4, 0, 3, 1, 0, 1, 2, 0, 2, 4, 0, 4, 3, 0, 3, 1, 0, 1, 2, 1, 3, 2, 3, 0, 4, 4, 1, 1, 3, 2, 0, 3, 4, 0, 1, 1, 0, 2, 2, 4, 1]) ∧ (asPoly 5 [2, 3, 0, 4, 1, 4, 3, 2, 3, 2, 1, 2, 1, 0, 4, 2, 0, 3, 4, 0, 1, 3, 0, 2, 1, 2, 4, 2, 4, 0, 2, 2, 3, 1, 4, 1, 2, 3, 2, 4, 1, 4, 3, 2, 3, 1, 4, 1, 2, 3, 4, 0, 3, 1, 0, 1, 2, 0, 2, 4, 0, 4, 3, 0, 3, 1, 0, 1, 2, 1, 3, 2, 3, 0, 4, 4, 1, 1, 3, 2, 0, 3, 4, 0, 1, 1, 0, 2, 2, 4, 1]).natDegree = deg [2, 3, 0, 4, 1, 4, 3, 2, 3, 2, 1, 2, 1, 0, 4, 2, 0, 3, 4, 0, 1, 3, 0, 2, 1, 2, 4, 2, 4, 0, 2, 2, 3, 1, 4, 1, 2, 3, 2, 4, 1, 4, 3, 2, 3, 1, 4, 1, 2, 3, 4, 0, 3, 1, 0, 1, 2, 0, 2, 4, 0, 4, 3, 0, 3, 1, 0, 1, 2, 1, 3, 2, 3, 0, 4, 4, 1, 1, 3, 2, 0, 3, 4, 0, 1, 1, 0, 2, 2, 4, 1] := by
  exact certifiedToList 5 90 Factor213.F [2, 3, 0, 4, 1, 4, 3, 2, 3, 2, 1, 2, 1, 0, 4, 2, 0, 3, 4, 0, 1, 3, 0, 2, 1, 2, 4, 2, 4, 0, 2, 2, 3, 1, 4, 1, 2, 3, 2, 4, 1, 4, 3, 2, 3, 1, 4, 1, 2, 3, 4, 0, 3, 1, 0, 1, 2, 0, 2, 4, 0, 4, 3, 0, 3, 1, 0, 1, 2, 1, 3, 2, 3, 0, 4, 4, 1, 1, 3, 2, 0, 3, 4, 0, 1, 1, 0, 2, 2, 4, 1] (by decide) (by decide) Factor213.certified
theorem product3 : factorsProduct 5 [[3, 1], [4, 2, 1], [2, 3, 0, 4, 1, 4, 3, 2, 3, 2, 1, 2, 1, 0, 4, 2, 0, 3, 4, 0, 1, 3, 0, 2, 1, 2, 4, 2, 4, 0, 2, 2, 3, 1, 4, 1, 2, 3, 2, 4, 1, 4, 3, 2, 3, 1, 4, 1, 2, 3, 4, 0, 3, 1, 0, 1, 2, 0, 2, 4, 0, 4, 3, 0, 3, 1, 0, 1, 2, 1, 3, 2, 3, 0, 4, 4, 1, 1, 3, 2, 0, 3, 4, 0, 1, 1, 0, 2, 2, 4, 1]] = RowsP5.row93 := by
  decide

theorem order : Irreducible (pascal ℚ 93).charpoly := by
  apply certifyOrderOfFactors 93 (by decide) [(2, [[1, 0, 0, 1, 1], [1, 1, 1, 1, 1], [1, 1, 0, 1, 1, 1], [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1], [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1]]), (3, [[1, 2, 1, 1], [2, 0, 0, 2, 1], [1, 2, 0, 2, 2, 0, 0, 2, 1], [1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1, 2, 2, 0, 0, 1, 2, 1, 1, 0, 0, 2, 0, 1], [1, 0, 0, 2, 1, 2, 1, 1, 2, 1, 2, 2, 0, 2, 1, 2, 1, 2, 2, 0, 2, 2, 2, 1, 1, 2, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 2, 2, 1, 1]]), (5, [[3, 1], [4, 2, 1], [2, 3, 0, 4, 1, 4, 3, 2, 3, 2, 1, 2, 1, 0, 4, 2, 0, 3, 4, 0, 1, 3, 0, 2, 1, 2, 4, 2, 4, 0, 2, 2, 3, 1, 4, 1, 2, 3, 2, 4, 1, 4, 3, 2, 3, 1, 4, 1, 2, 3, 4, 0, 3, 1, 0, 1, 2, 0, 2, 4, 0, 4, 3, 0, 3, 1, 0, 1, 2, 1, 3, 2, 3, 0, 4, 4, 1, 1, 3, 2, 0, 3, 4, 0, 1, 1, 0, 2, 2, 4, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 93 2 _ _ RowsP2.rowChecked93 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
    · refine ⟨by norm_num, ?_, certifyReduction 93 3 _ _ RowsP3.rowChecked93 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
    · refine ⟨by norm_num, ?_, certifyReduction 93 5 _ _ RowsP5.rowChecked93 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
  · decide

end ShiftedPascal.Order93
