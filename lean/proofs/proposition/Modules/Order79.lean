import Factors2
import Factors55
import Factors56
import PackedAssembly
import RowsP2
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order79

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]).natDegree = deg [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1] := by
  exact certifiedToList 2 26 Factor6.F [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1] (by decide) (by decide) Factor6.certified
theorem factor1_3 : (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]).natDegree = deg [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] := by
  exact certifiedToList 2 52 Factor164.F [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] (by decide) (by decide) Factor164.certified
theorem product1 : factorsProduct 2 [[1, 1], [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]] = RowsP2.row79 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1]) ∧ (asPoly 3 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 2, 1]) ∧ (asPoly 3 [2, 2, 2, 1]).natDegree = deg [2, 2, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 2, 1] (by decide)
theorem factor2_3 : (asPoly 3 [1, 2, 2, 2, 1, 2, 2, 0, 2, 1, 2, 0, 0, 0, 2, 2, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 2, 2, 1, 2, 2, 0, 2, 1, 2, 0, 0, 0, 2, 2, 2, 1, 1]) ∧ (asPoly 3 [1, 2, 2, 2, 1, 2, 2, 0, 2, 1, 2, 0, 0, 0, 2, 2, 2, 1, 1]).natDegree = deg [1, 2, 2, 2, 1, 2, 2, 0, 2, 1, 2, 0, 0, 0, 2, 2, 2, 1, 1] := by
  exact certifiedToList 3 18 Factor165.F [1, 2, 2, 2, 1, 2, 2, 0, 2, 1, 2, 0, 0, 0, 2, 2, 2, 1, 1] (by decide) (by decide) Factor165.certified
theorem factor2_4 : (asPoly 3 [2, 0, 2, 2, 2, 0, 2, 1, 0, 0, 1, 0, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 0, 2, 2, 2, 0, 2, 1, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 2, 2, 2, 0, 2, 1, 0, 0, 1, 0, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 0, 2, 2, 2, 0, 2, 1, 2, 0, 1]) ∧ (asPoly 3 [2, 0, 2, 2, 2, 0, 2, 1, 0, 0, 1, 0, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 0, 2, 2, 2, 0, 2, 1, 2, 0, 1]).natDegree = deg [2, 0, 2, 2, 2, 0, 2, 1, 0, 0, 1, 0, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 0, 2, 2, 2, 0, 2, 1, 2, 0, 1] := by
  exact certifiedToList 3 57 Factor166.F [2, 0, 2, 2, 2, 0, 2, 1, 0, 0, 1, 0, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 0, 2, 2, 2, 0, 2, 1, 2, 0, 1] (by decide) (by decide) Factor166.certified
theorem product2 : factorsProduct 3 [[2, 1], [2, 2, 2, 1], [1, 2, 2, 2, 1, 2, 2, 0, 2, 1, 2, 0, 0, 0, 2, 2, 2, 1, 1], [2, 0, 2, 2, 2, 0, 2, 1, 0, 0, 1, 0, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 0, 2, 2, 2, 0, 2, 1, 2, 0, 1]] = RowsP3.row79 := by
  decide

theorem factor3_1 : (asPoly 5 [4, 2, 4, 4, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 2, 4, 4, 1, 1]) ∧ (asPoly 5 [4, 2, 4, 4, 1, 1]).natDegree = deg [4, 2, 4, 4, 1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 2, 4, 4, 1, 1] (by decide)
theorem factor3_2 : (asPoly 5 [1, 1, 0, 4, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 1, 0, 4, 4, 1]) ∧ (asPoly 5 [1, 1, 0, 4, 4, 1]).natDegree = deg [1, 1, 0, 4, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 1, 0, 4, 4, 1] (by decide)
theorem factor3_3 : (asPoly 5 [4, 0, 4, 4, 0, 3, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 0, 4, 4, 0, 3, 1, 1, 1]) ∧ (asPoly 5 [4, 0, 4, 4, 0, 3, 1, 1, 1]).natDegree = deg [4, 0, 4, 4, 0, 3, 1, 1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 0, 4, 4, 0, 3, 1, 1, 1] (by decide)
theorem factor3_4 : (asPoly 5 [4, 1, 0, 2, 0, 2, 0, 2, 2, 4, 0, 0, 0, 0, 1, 1, 0, 4, 1, 2, 0, 1, 3, 2, 3, 3, 4, 4, 4, 3, 4, 0, 2, 1, 0, 4, 0, 0, 0, 1, 4, 0, 1, 1, 0, 3, 3, 0, 3, 2, 2, 2, 2, 4, 4, 2, 3, 4, 1, 3, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 1, 0, 2, 0, 2, 0, 2, 2, 4, 0, 0, 0, 0, 1, 1, 0, 4, 1, 2, 0, 1, 3, 2, 3, 3, 4, 4, 4, 3, 4, 0, 2, 1, 0, 4, 0, 0, 0, 1, 4, 0, 1, 1, 0, 3, 3, 0, 3, 2, 2, 2, 2, 4, 4, 2, 3, 4, 1, 3, 4, 1]) ∧ (asPoly 5 [4, 1, 0, 2, 0, 2, 0, 2, 2, 4, 0, 0, 0, 0, 1, 1, 0, 4, 1, 2, 0, 1, 3, 2, 3, 3, 4, 4, 4, 3, 4, 0, 2, 1, 0, 4, 0, 0, 0, 1, 4, 0, 1, 1, 0, 3, 3, 0, 3, 2, 2, 2, 2, 4, 4, 2, 3, 4, 1, 3, 4, 1]).natDegree = deg [4, 1, 0, 2, 0, 2, 0, 2, 2, 4, 0, 0, 0, 0, 1, 1, 0, 4, 1, 2, 0, 1, 3, 2, 3, 3, 4, 4, 4, 3, 4, 0, 2, 1, 0, 4, 0, 0, 0, 1, 4, 0, 1, 1, 0, 3, 3, 0, 3, 2, 2, 2, 2, 4, 4, 2, 3, 4, 1, 3, 4, 1] := by
  exact certifiedToList 5 61 Factor167.F [4, 1, 0, 2, 0, 2, 0, 2, 2, 4, 0, 0, 0, 0, 1, 1, 0, 4, 1, 2, 0, 1, 3, 2, 3, 3, 4, 4, 4, 3, 4, 0, 2, 1, 0, 4, 0, 0, 0, 1, 4, 0, 1, 1, 0, 3, 3, 0, 3, 2, 2, 2, 2, 4, 4, 2, 3, 4, 1, 3, 4, 1] (by decide) (by decide) Factor167.certified
theorem product3 : factorsProduct 5 [[4, 2, 4, 4, 1, 1], [1, 1, 0, 4, 4, 1], [4, 0, 4, 4, 0, 3, 1, 1, 1], [4, 1, 0, 2, 0, 2, 0, 2, 2, 4, 0, 0, 0, 0, 1, 1, 0, 4, 1, 2, 0, 1, 3, 2, 3, 3, 4, 4, 4, 3, 4, 0, 2, 1, 0, 4, 0, 0, 0, 1, 4, 0, 1, 1, 0, 3, 3, 0, 3, 2, 2, 2, 2, 4, 4, 2, 3, 4, 1, 3, 4, 1]] = RowsP5.row79 := by
  decide

theorem order : Irreducible (pascal ℚ 79).charpoly := by
  apply certifyOrderOfFactors 79 (by decide) [(2, [[1, 1], [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]]), (3, [[2, 1], [2, 2, 2, 1], [1, 2, 2, 2, 1, 2, 2, 0, 2, 1, 2, 0, 0, 0, 2, 2, 2, 1, 1], [2, 0, 2, 2, 2, 0, 2, 1, 0, 0, 1, 0, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 0, 2, 2, 2, 0, 2, 1, 2, 0, 1]]), (5, [[4, 2, 4, 4, 1, 1], [1, 1, 0, 4, 4, 1], [4, 0, 4, 4, 0, 3, 1, 1, 1], [4, 1, 0, 2, 0, 2, 0, 2, 2, 4, 0, 0, 0, 0, 1, 1, 0, 4, 1, 2, 0, 1, 3, 2, 3, 3, 4, 4, 4, 3, 4, 0, 2, 1, 0, 4, 0, 0, 0, 1, 4, 0, 1, 1, 0, 3, 3, 0, 3, 2, 2, 2, 2, 4, 4, 2, 3, 4, 1, 3, 4, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 79 2 _ _ RowsP2.rowChecked79 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
    · refine ⟨by norm_num, ?_, certifyReduction 79 3 _ _ RowsP3.rowChecked79 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
    · refine ⟨by norm_num, ?_, certifyReduction 79 5 _ _ RowsP5.rowChecked79 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
  · decide

end ShiftedPascal.Order79
