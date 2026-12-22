import Factors6
import Factors7
import PackedAssembly
import RowsP19
import RowsP2
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order34

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1]).natDegree = deg [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1] := by
  exact certifiedToList 2 22 Factor18.F [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1] (by decide) (by decide) Factor18.certified
theorem product1 : factorsProduct 2 [[1, 1], [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1]] = RowsP2.row34 := by
  decide

theorem factor2_1 : (asPoly 5 [1, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 1]) ∧ (asPoly 5 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 1] (by decide)
theorem factor2_2 : (asPoly 5 [3, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 1]) ∧ (asPoly 5 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 1] (by decide)
theorem factor2_3 : (asPoly 5 [4, 3, 2, 0, 2, 0, 1, 2, 2, 0, 3, 2, 1, 2, 3, 0, 3, 3, 1, 4, 0, 4, 4, 3, 2, 1, 1, 4, 3, 4, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 3, 2, 0, 2, 0, 1, 2, 2, 0, 3, 2, 1, 2, 3, 0, 3, 3, 1, 4, 0, 4, 4, 3, 2, 1, 1, 4, 3, 4, 3, 1]) ∧ (asPoly 5 [4, 3, 2, 0, 2, 0, 1, 2, 2, 0, 3, 2, 1, 2, 3, 0, 3, 3, 1, 4, 0, 4, 4, 3, 2, 1, 1, 4, 3, 4, 3, 1]).natDegree = deg [4, 3, 2, 0, 2, 0, 1, 2, 2, 0, 3, 2, 1, 2, 3, 0, 3, 3, 1, 4, 0, 4, 4, 3, 2, 1, 1, 4, 3, 4, 3, 1] := by
  exact certifiedToList 5 31 Factor19.F [4, 3, 2, 0, 2, 0, 1, 2, 2, 0, 3, 2, 1, 2, 3, 0, 3, 3, 1, 4, 0, 4, 4, 3, 2, 1, 1, 4, 3, 4, 3, 1] (by decide) (by decide) Factor19.certified
theorem product2 : factorsProduct 5 [[1, 1], [3, 1], [3, 1], [4, 3, 2, 0, 2, 0, 1, 2, 2, 0, 3, 2, 1, 2, 3, 0, 3, 3, 1, 4, 0, 4, 4, 3, 2, 1, 1, 4, 3, 4, 3, 1]] = RowsP5.row34 := by
  decide

theorem factor3_1 : (asPoly 19 [1, 15, 4, 2, 15, 4, 12, 17, 6, 8, 15, 3, 8, 7, 11, 16, 1, 0, 0, 18, 11, 15, 8, 10, 1, 12, 16, 18, 1, 16, 9, 3, 16, 13, 1]).Monic ∧
    Irreducible (asPoly 19 [1, 15, 4, 2, 15, 4, 12, 17, 6, 8, 15, 3, 8, 7, 11, 16, 1, 0, 0, 18, 11, 15, 8, 10, 1, 12, 16, 18, 1, 16, 9, 3, 16, 13, 1]) ∧ (asPoly 19 [1, 15, 4, 2, 15, 4, 12, 17, 6, 8, 15, 3, 8, 7, 11, 16, 1, 0, 0, 18, 11, 15, 8, 10, 1, 12, 16, 18, 1, 16, 9, 3, 16, 13, 1]).natDegree = deg [1, 15, 4, 2, 15, 4, 12, 17, 6, 8, 15, 3, 8, 7, 11, 16, 1, 0, 0, 18, 11, 15, 8, 10, 1, 12, 16, 18, 1, 16, 9, 3, 16, 13, 1] := by
  exact certifiedToList 19 34 Factor20.F [1, 15, 4, 2, 15, 4, 12, 17, 6, 8, 15, 3, 8, 7, 11, 16, 1, 0, 0, 18, 11, 15, 8, 10, 1, 12, 16, 18, 1, 16, 9, 3, 16, 13, 1] (by decide) (by decide) Factor20.certified
theorem product3 : factorsProduct 19 [[1, 15, 4, 2, 15, 4, 12, 17, 6, 8, 15, 3, 8, 7, 11, 16, 1, 0, 0, 18, 11, 15, 8, 10, 1, 12, 16, 18, 1, 16, 9, 3, 16, 13, 1]] = RowsP19.row34 := by
  decide

theorem order : Irreducible (pascal ℚ 34).charpoly := by
  apply certifyOrderOfFactors 34 (by decide) [(2, [[1, 1], [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1]]), (5, [[1, 1], [3, 1], [3, 1], [4, 3, 2, 0, 2, 0, 1, 2, 2, 0, 3, 2, 1, 2, 3, 0, 3, 3, 1, 4, 0, 4, 4, 3, 2, 1, 1, 4, 3, 4, 3, 1]]), (19, [[1, 15, 4, 2, 15, 4, 12, 17, 6, 8, 15, 3, 8, 7, 11, 16, 1, 0, 0, 18, 11, 15, 8, 10, 1, 12, 16, 18, 1, 16, 9, 3, 16, 13, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 34 2 _ _ RowsP2.rowChecked34 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
    · refine ⟨by norm_num, ?_, certifyReduction 34 5 _ _ RowsP5.rowChecked34 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_2
      · exact factor2_3
    · refine ⟨by norm_num, ?_, certifyReduction 34 19 _ _ RowsP19.rowChecked34 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst f
      exact factor3_1
  · decide

end ShiftedPascal.Order34
