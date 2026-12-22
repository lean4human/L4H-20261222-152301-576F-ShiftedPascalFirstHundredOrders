import Factors24
import Factors67
import Factors68
import Factors69
import Factors70
import PackedAssembly
import RowsP2
import RowsP3
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order92

theorem factor1_1 : (asPoly 2 [1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1]) ∧ (asPoly 2 [1, 1, 1]).natDegree = deg [1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1]).natDegree = deg [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] := by
  exact certifiedToList 2 18 Factor200.F [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] (by decide) (by decide) Factor200.certified
theorem factor1_3 : (asPoly 2 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1]).natDegree = deg [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1] := by
  exact certifiedToList 2 18 Factor201.F [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1] (by decide) (by decide) Factor201.certified
theorem factor1_4 : (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]).natDegree = deg [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1] := by
  exact certifiedToList 2 18 Factor71.F [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1] (by decide) (by decide) Factor71.certified
theorem factor1_5 : (asPoly 2 [1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1]).natDegree = deg [1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1] := by
  exact certifiedToList 2 18 Factor202.F [1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1] (by decide) (by decide) Factor202.certified
theorem factor1_6 : (asPoly 2 [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1]).natDegree = deg [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] := by
  exact certifiedToList 2 18 Factor203.F [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] (by decide) (by decide) Factor203.certified
theorem product1 : factorsProduct 2 [[1, 1, 1], [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1], [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1], [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1], [1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1], [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1]] = RowsP2.row92 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1]) ∧ (asPoly 3 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 1, 2, 0, 1, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 2, 0, 1, 2, 1]) ∧ (asPoly 3 [1, 1, 2, 0, 1, 2, 1]).natDegree = deg [1, 1, 2, 0, 1, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 2, 0, 1, 2, 1] (by decide)
theorem factor2_3 : (asPoly 3 [1, 2, 2, 1, 1, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 2, 1, 1, 2, 0, 1]) ∧ (asPoly 3 [1, 2, 2, 1, 1, 2, 0, 1]).natDegree = deg [1, 2, 2, 1, 1, 2, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 2, 1, 1, 2, 0, 1] (by decide)
theorem factor2_4 : (asPoly 3 [2, 2, 1, 0, 0, 0, 1, 1, 2, 2, 1, 2, 2, 1, 2, 0, 2, 2, 0, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1, 0, 0, 0, 1, 1, 2, 2, 1, 2, 2, 1, 2, 0, 2, 2, 0, 2, 2, 1]) ∧ (asPoly 3 [2, 2, 1, 0, 0, 0, 1, 1, 2, 2, 1, 2, 2, 1, 2, 0, 2, 2, 0, 2, 2, 1]).natDegree = deg [2, 2, 1, 0, 0, 0, 1, 1, 2, 2, 1, 2, 2, 1, 2, 0, 2, 2, 0, 2, 2, 1] := by
  exact certifiedToList 3 21 Factor204.F [2, 2, 1, 0, 0, 0, 1, 1, 2, 2, 1, 2, 2, 1, 2, 0, 2, 2, 0, 2, 2, 1] (by decide) (by decide) Factor204.certified
theorem factor2_5 : (asPoly 3 [2, 0, 2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1]) ∧ (asPoly 3 [2, 0, 2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1]).natDegree = deg [2, 0, 2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1] := by
  exact certifiedToList 3 24 Factor205.F [2, 0, 2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1] (by decide) (by decide) Factor205.certified
theorem factor2_6 : (asPoly 3 [2, 0, 1, 0, 2, 2, 2, 2, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 2, 2, 0, 1, 1, 0, 1, 2, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 1, 0, 2, 2, 2, 2, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 2, 2, 0, 1, 1, 0, 1, 2, 1, 1, 0, 1]) ∧ (asPoly 3 [2, 0, 1, 0, 2, 2, 2, 2, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 2, 2, 0, 1, 1, 0, 1, 2, 1, 1, 0, 1]).natDegree = deg [2, 0, 1, 0, 2, 2, 2, 2, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 2, 2, 0, 1, 1, 0, 1, 2, 1, 1, 0, 1] := by
  exact certifiedToList 3 33 Factor206.F [2, 0, 1, 0, 2, 2, 2, 2, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 2, 2, 0, 1, 1, 0, 1, 2, 1, 1, 0, 1] (by decide) (by decide) Factor206.certified
theorem product2 : factorsProduct 3 [[2, 1], [1, 1, 2, 0, 1, 2, 1], [1, 2, 2, 1, 1, 2, 0, 1], [2, 2, 1, 0, 0, 0, 1, 1, 2, 2, 1, 2, 2, 1, 2, 0, 2, 2, 0, 2, 2, 1], [2, 0, 2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1], [2, 0, 1, 0, 2, 2, 2, 2, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 2, 2, 0, 1, 1, 0, 1, 2, 1, 1, 0, 1]] = RowsP3.row92 := by
  decide

theorem factor3_1 : (asPoly 7 [5, 2, 0, 4, 6, 2, 2, 6, 0, 1, 0, 4, 2, 0, 5, 5, 6, 5, 6, 4, 1, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 7 [5, 2, 0, 4, 6, 2, 2, 6, 0, 1, 0, 4, 2, 0, 5, 5, 6, 5, 6, 4, 1, 2, 2, 1]) ∧ (asPoly 7 [5, 2, 0, 4, 6, 2, 2, 6, 0, 1, 0, 4, 2, 0, 5, 5, 6, 5, 6, 4, 1, 2, 2, 1]).natDegree = deg [5, 2, 0, 4, 6, 2, 2, 6, 0, 1, 0, 4, 2, 0, 5, 5, 6, 5, 6, 4, 1, 2, 2, 1] := by
  exact certifiedToList 7 23 Factor207.F [5, 2, 0, 4, 6, 2, 2, 6, 0, 1, 0, 4, 2, 0, 5, 5, 6, 5, 6, 4, 1, 2, 2, 1] (by decide) (by decide) Factor207.certified
theorem factor3_2 : (asPoly 7 [3, 1, 4, 3, 0, 0, 1, 0, 6, 0, 2, 2, 3, 4, 6, 6, 3, 1, 6, 6, 0, 4, 3, 0, 4, 1, 5, 3, 5, 5, 6, 2, 0, 4, 4, 1, 6, 6, 0, 2, 6, 5, 3, 5, 6, 0, 4, 6, 4, 3, 3, 3, 0, 2, 5, 4, 6, 0, 2, 4, 4, 5, 0, 5, 0, 4, 4, 4, 4, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 1, 4, 3, 0, 0, 1, 0, 6, 0, 2, 2, 3, 4, 6, 6, 3, 1, 6, 6, 0, 4, 3, 0, 4, 1, 5, 3, 5, 5, 6, 2, 0, 4, 4, 1, 6, 6, 0, 2, 6, 5, 3, 5, 6, 0, 4, 6, 4, 3, 3, 3, 0, 2, 5, 4, 6, 0, 2, 4, 4, 5, 0, 5, 0, 4, 4, 4, 4, 1]) ∧ (asPoly 7 [3, 1, 4, 3, 0, 0, 1, 0, 6, 0, 2, 2, 3, 4, 6, 6, 3, 1, 6, 6, 0, 4, 3, 0, 4, 1, 5, 3, 5, 5, 6, 2, 0, 4, 4, 1, 6, 6, 0, 2, 6, 5, 3, 5, 6, 0, 4, 6, 4, 3, 3, 3, 0, 2, 5, 4, 6, 0, 2, 4, 4, 5, 0, 5, 0, 4, 4, 4, 4, 1]).natDegree = deg [3, 1, 4, 3, 0, 0, 1, 0, 6, 0, 2, 2, 3, 4, 6, 6, 3, 1, 6, 6, 0, 4, 3, 0, 4, 1, 5, 3, 5, 5, 6, 2, 0, 4, 4, 1, 6, 6, 0, 2, 6, 5, 3, 5, 6, 0, 4, 6, 4, 3, 3, 3, 0, 2, 5, 4, 6, 0, 2, 4, 4, 5, 0, 5, 0, 4, 4, 4, 4, 1] := by
  exact certifiedToList 7 69 Factor208.F [3, 1, 4, 3, 0, 0, 1, 0, 6, 0, 2, 2, 3, 4, 6, 6, 3, 1, 6, 6, 0, 4, 3, 0, 4, 1, 5, 3, 5, 5, 6, 2, 0, 4, 4, 1, 6, 6, 0, 2, 6, 5, 3, 5, 6, 0, 4, 6, 4, 3, 3, 3, 0, 2, 5, 4, 6, 0, 2, 4, 4, 5, 0, 5, 0, 4, 4, 4, 4, 1] (by decide) (by decide) Factor208.certified
theorem product3 : factorsProduct 7 [[5, 2, 0, 4, 6, 2, 2, 6, 0, 1, 0, 4, 2, 0, 5, 5, 6, 5, 6, 4, 1, 2, 2, 1], [3, 1, 4, 3, 0, 0, 1, 0, 6, 0, 2, 2, 3, 4, 6, 6, 3, 1, 6, 6, 0, 4, 3, 0, 4, 1, 5, 3, 5, 5, 6, 2, 0, 4, 4, 1, 6, 6, 0, 2, 6, 5, 3, 5, 6, 0, 4, 6, 4, 3, 3, 3, 0, 2, 5, 4, 6, 0, 2, 4, 4, 5, 0, 5, 0, 4, 4, 4, 4, 1]] = RowsP7.row92 := by
  decide

theorem order : Irreducible (pascal ℚ 92).charpoly := by
  apply certifyOrderOfFactors 92 (by decide) [(2, [[1, 1, 1], [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1], [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1], [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1], [1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1], [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1]]), (3, [[2, 1], [1, 1, 2, 0, 1, 2, 1], [1, 2, 2, 1, 1, 2, 0, 1], [2, 2, 1, 0, 0, 0, 1, 1, 2, 2, 1, 2, 2, 1, 2, 0, 2, 2, 0, 2, 2, 1], [2, 0, 2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1], [2, 0, 1, 0, 2, 2, 2, 2, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 2, 2, 0, 1, 1, 0, 1, 2, 1, 1, 0, 1]]), (7, [[5, 2, 0, 4, 6, 2, 2, 6, 0, 1, 0, 4, 2, 0, 5, 5, 6, 5, 6, 4, 1, 2, 2, 1], [3, 1, 4, 3, 0, 0, 1, 0, 6, 0, 2, 2, 3, 4, 6, 6, 3, 1, 6, 6, 0, 4, 3, 0, 4, 1, 5, 3, 5, 5, 6, 2, 0, 4, 4, 1, 6, 6, 0, 2, 6, 5, 3, 5, 6, 0, 4, 6, 4, 3, 3, 3, 0, 2, 5, 4, 6, 0, 2, 4, 4, 5, 0, 5, 0, 4, 4, 4, 4, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 92 2 _ _ RowsP2.rowChecked92 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
      · exact factor1_6
    · refine ⟨by norm_num, ?_, certifyReduction 92 3 _ _ RowsP3.rowChecked92 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
      · exact factor2_6
    · refine ⟨by norm_num, ?_, certifyReduction 92 7 _ _ RowsP7.rowChecked92 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
  · decide

end ShiftedPascal.Order92
