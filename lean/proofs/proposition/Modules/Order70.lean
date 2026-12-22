import Factors1
import Factors40
import Factors41
import PackedAssembly
import RowsP2
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order70

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1]).natDegree = deg [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1] := by
  exact certifiedToList 2 23 Factor3.F [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1] (by decide) (by decide) Factor3.certified
theorem factor1_3 : (asPoly 2 [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]).natDegree = deg [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  exact certifiedToList 2 46 Factor120.F [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1] (by decide) (by decide) Factor120.certified
theorem product1 : factorsProduct 2 [[1, 1], [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]] = RowsP2.row70 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1]) ∧ (asPoly 3 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 2, 1, 2, 1, 0, 2, 1, 0, 0, 2, 1, 0, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 0, 2, 1, 1, 1, 2, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 1, 2, 1, 0, 2, 1, 0, 0, 2, 1, 0, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 0, 2, 1, 1, 1, 2, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 1]) ∧ (asPoly 3 [1, 2, 1, 2, 1, 0, 2, 1, 0, 0, 2, 1, 0, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 0, 2, 1, 1, 1, 2, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 1]).natDegree = deg [1, 2, 1, 2, 1, 0, 2, 1, 0, 0, 2, 1, 0, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 0, 2, 1, 1, 1, 2, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 1] := by
  exact certifiedToList 3 68 Factor121.F [1, 2, 1, 2, 1, 0, 2, 1, 0, 0, 2, 1, 0, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 0, 2, 1, 1, 1, 2, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 1] (by decide) (by decide) Factor121.certified
theorem product2 : factorsProduct 3 [[2, 1], [2, 1], [1, 2, 1, 2, 1, 0, 2, 1, 0, 0, 2, 1, 0, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 0, 2, 1, 1, 1, 2, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 1]] = RowsP3.row70 := by
  decide

theorem factor3_1 : (asPoly 5 [1, 3, 4, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 3, 4, 0, 1]) ∧ (asPoly 5 [1, 3, 4, 0, 1]).natDegree = deg [1, 3, 4, 0, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 3, 4, 0, 1] (by decide)
theorem factor3_2 : (asPoly 5 [4, 4, 1, 1, 2, 3, 1, 4, 0, 0, 4, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 4, 1, 1, 2, 3, 1, 4, 0, 0, 4, 2, 1, 1]) ∧ (asPoly 5 [4, 4, 1, 1, 2, 3, 1, 4, 0, 0, 4, 2, 1, 1]).natDegree = deg [4, 4, 1, 1, 2, 3, 1, 4, 0, 0, 4, 2, 1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 4, 1, 1, 2, 3, 1, 4, 0, 0, 4, 2, 1, 1] (by decide)
theorem factor3_3 : (asPoly 5 [1, 1, 2, 0, 4, 2, 4, 0, 1, 4, 2, 3, 0, 2, 1, 0, 4, 2, 3, 4, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 1, 2, 0, 4, 2, 4, 0, 1, 4, 2, 3, 0, 2, 1, 0, 4, 2, 3, 4, 0, 1]) ∧ (asPoly 5 [1, 1, 2, 0, 4, 2, 4, 0, 1, 4, 2, 3, 0, 2, 1, 0, 4, 2, 3, 4, 0, 1]).natDegree = deg [1, 1, 2, 0, 4, 2, 4, 0, 1, 4, 2, 3, 0, 2, 1, 0, 4, 2, 3, 4, 0, 1] := by
  exact certifiedToList 5 21 Factor122.F [1, 1, 2, 0, 4, 2, 4, 0, 1, 4, 2, 3, 0, 2, 1, 0, 4, 2, 3, 4, 0, 1] (by decide) (by decide) Factor122.certified
theorem factor3_4 : (asPoly 5 [4, 3, 1, 3, 4, 1, 0, 3, 3, 3, 1, 3, 0, 3, 1, 3, 1, 4, 1, 2, 2, 3, 2, 3, 1, 4, 4, 3, 0, 1, 1, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 3, 1, 3, 4, 1, 0, 3, 3, 3, 1, 3, 0, 3, 1, 3, 1, 4, 1, 2, 2, 3, 2, 3, 1, 4, 4, 3, 0, 1, 1, 4, 1]) ∧ (asPoly 5 [4, 3, 1, 3, 4, 1, 0, 3, 3, 3, 1, 3, 0, 3, 1, 3, 1, 4, 1, 2, 2, 3, 2, 3, 1, 4, 4, 3, 0, 1, 1, 4, 1]).natDegree = deg [4, 3, 1, 3, 4, 1, 0, 3, 3, 3, 1, 3, 0, 3, 1, 3, 1, 4, 1, 2, 2, 3, 2, 3, 1, 4, 4, 3, 0, 1, 1, 4, 1] := by
  exact certifiedToList 5 32 Factor123.F [4, 3, 1, 3, 4, 1, 0, 3, 3, 3, 1, 3, 0, 3, 1, 3, 1, 4, 1, 2, 2, 3, 2, 3, 1, 4, 4, 3, 0, 1, 1, 4, 1] (by decide) (by decide) Factor123.certified
theorem product3 : factorsProduct 5 [[1, 3, 4, 0, 1], [4, 4, 1, 1, 2, 3, 1, 4, 0, 0, 4, 2, 1, 1], [1, 1, 2, 0, 4, 2, 4, 0, 1, 4, 2, 3, 0, 2, 1, 0, 4, 2, 3, 4, 0, 1], [4, 3, 1, 3, 4, 1, 0, 3, 3, 3, 1, 3, 0, 3, 1, 3, 1, 4, 1, 2, 2, 3, 2, 3, 1, 4, 4, 3, 0, 1, 1, 4, 1]] = RowsP5.row70 := by
  decide

theorem order : Irreducible (pascal ℚ 70).charpoly := by
  apply certifyOrderOfFactors 70 (by decide) [(2, [[1, 1], [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]]), (3, [[2, 1], [2, 1], [1, 2, 1, 2, 1, 0, 2, 1, 0, 0, 2, 1, 0, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 0, 2, 1, 1, 1, 2, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 1]]), (5, [[1, 3, 4, 0, 1], [4, 4, 1, 1, 2, 3, 1, 4, 0, 0, 4, 2, 1, 1], [1, 1, 2, 0, 4, 2, 4, 0, 1, 4, 2, 3, 0, 2, 1, 0, 4, 2, 3, 4, 0, 1], [4, 3, 1, 3, 4, 1, 0, 3, 3, 3, 1, 3, 0, 3, 1, 3, 1, 4, 1, 2, 2, 3, 2, 3, 1, 4, 4, 3, 0, 1, 1, 4, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 70 2 _ _ RowsP2.rowChecked70 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
    · refine ⟨by norm_num, ?_, certifyReduction 70 3 _ _ RowsP3.rowChecked70 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_1
      · exact factor2_2
    · refine ⟨by norm_num, ?_, certifyReduction 70 5 _ _ RowsP5.rowChecked70 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
  · decide

end ShiftedPascal.Order70
