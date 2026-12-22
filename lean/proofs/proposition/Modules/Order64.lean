import Factors34
import Factors35
import PackedAssembly
import RowsP2
import RowsP3
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order64

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 0, 0, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 0, 0, 1, 1]).natDegree = deg [1, 0, 0, 0, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 0, 0, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 0, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 0, 1, 1]).natDegree = deg [1, 1, 0, 1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 0, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 0, 0, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 1, 0, 1, 1]).natDegree = deg [1, 1, 0, 0, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 0, 1, 0, 1, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 0, 1, 0, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 0, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 0, 1, 0, 1, 1]).natDegree = deg [1, 0, 1, 0, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 0, 1, 0, 1, 1] (by decide)
theorem factor1_6 : (asPoly 2 [1, 0, 1, 0, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 0, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 0, 0, 1, 1, 1]).natDegree = deg [1, 0, 1, 0, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 0, 0, 1, 1, 1] (by decide)
theorem factor1_7 : (asPoly 2 [1, 1, 1, 1, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 0, 1, 1, 1]).natDegree = deg [1, 1, 1, 1, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 1, 0, 1, 1, 1] (by decide)
theorem factor1_8 : (asPoly 2 [1, 0, 0, 0, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 1, 1, 1, 1]).natDegree = deg [1, 0, 0, 0, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 0, 1, 1, 1, 1] (by decide)
theorem factor1_9 : (asPoly 2 [1, 1, 1, 0, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 1, 1, 1, 1]).natDegree = deg [1, 1, 1, 0, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 0, 1, 1, 1, 1] (by decide)
theorem factor1_10 : (asPoly 2 [1, 0, 1, 1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1, 1, 1, 1, 1]).natDegree = deg [1, 0, 1, 1, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1, 1, 1, 1, 1] (by decide)
theorem product1 : factorsProduct 2 [[1, 1], [1, 0, 0, 0, 0, 0, 1, 1], [1, 1, 0, 1, 0, 0, 1, 1], [1, 1, 0, 0, 1, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 0, 1, 1, 1], [1, 1, 1, 1, 0, 1, 1, 1], [1, 0, 0, 0, 1, 1, 1, 1], [1, 1, 1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 1, 1, 1, 1]] = RowsP2.row64 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 0, 1]) ∧ (asPoly 3 [2, 2, 0, 1]).natDegree = deg [2, 2, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 0, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 2, 0, 2, 0, 0, 1, 2, 0, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 0, 2, 0, 0, 1, 2, 0, 0, 1, 0, 1]) ∧ (asPoly 3 [2, 2, 0, 2, 0, 0, 1, 2, 0, 0, 1, 0, 1]).natDegree = deg [2, 2, 0, 2, 0, 0, 1, 2, 0, 0, 1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 0, 2, 0, 0, 1, 2, 0, 0, 1, 0, 1] (by decide)
theorem factor2_3 : (asPoly 3 [1, 1, 0, 0, 2, 0, 0, 2, 2, 1, 0, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 0, 0, 2, 0, 0, 2, 2, 1, 0, 0, 0, 1, 1]) ∧ (asPoly 3 [1, 1, 0, 0, 2, 0, 0, 2, 2, 1, 0, 0, 0, 1, 1]).natDegree = deg [1, 1, 0, 0, 2, 0, 0, 2, 2, 1, 0, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 0, 0, 2, 0, 0, 2, 2, 1, 0, 0, 0, 1, 1] (by decide)
theorem factor2_4 : (asPoly 3 [1, 0, 1, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 1, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 2, 1, 1]) ∧ (asPoly 3 [1, 0, 1, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 2, 1, 1]).natDegree = deg [1, 0, 1, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 2, 1, 1] := by
  exact certifiedToList 3 35 Factor102.F [1, 0, 1, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 2, 1, 1] (by decide) (by decide) Factor102.certified
theorem product2 : factorsProduct 3 [[2, 2, 0, 1], [2, 2, 0, 2, 0, 0, 1, 2, 0, 0, 1, 0, 1], [1, 1, 0, 0, 2, 0, 0, 2, 2, 1, 0, 0, 0, 1, 1], [1, 0, 1, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 2, 1, 1]] = RowsP3.row64 := by
  decide

theorem factor3_1 : (asPoly 7 [5, 1]).Monic ∧
    Irreducible (asPoly 7 [5, 1]) ∧ (asPoly 7 [5, 1]).natDegree = deg [5, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [5, 1] (by decide)
theorem factor3_2 : (asPoly 7 [2, 0, 1, 5, 6, 6, 6, 6, 6, 1]).Monic ∧
    Irreducible (asPoly 7 [2, 0, 1, 5, 6, 6, 6, 6, 6, 1]) ∧ (asPoly 7 [2, 0, 1, 5, 6, 6, 6, 6, 6, 1]).natDegree = deg [2, 0, 1, 5, 6, 6, 6, 6, 6, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [2, 0, 1, 5, 6, 6, 6, 6, 6, 1] (by decide)
theorem factor3_3 : (asPoly 7 [1, 0, 5, 0, 1, 0, 5, 4, 3, 0, 5, 3, 4, 0, 0, 5, 6, 0, 5, 0, 0, 2, 6, 4, 3, 1, 0, 4, 0, 5, 5, 1, 1, 0, 6, 6, 4, 3, 3, 0, 2, 1, 0, 1, 1, 3, 2, 5, 6, 6, 3, 6, 4, 1]).Monic ∧
    Irreducible (asPoly 7 [1, 0, 5, 0, 1, 0, 5, 4, 3, 0, 5, 3, 4, 0, 0, 5, 6, 0, 5, 0, 0, 2, 6, 4, 3, 1, 0, 4, 0, 5, 5, 1, 1, 0, 6, 6, 4, 3, 3, 0, 2, 1, 0, 1, 1, 3, 2, 5, 6, 6, 3, 6, 4, 1]) ∧ (asPoly 7 [1, 0, 5, 0, 1, 0, 5, 4, 3, 0, 5, 3, 4, 0, 0, 5, 6, 0, 5, 0, 0, 2, 6, 4, 3, 1, 0, 4, 0, 5, 5, 1, 1, 0, 6, 6, 4, 3, 3, 0, 2, 1, 0, 1, 1, 3, 2, 5, 6, 6, 3, 6, 4, 1]).natDegree = deg [1, 0, 5, 0, 1, 0, 5, 4, 3, 0, 5, 3, 4, 0, 0, 5, 6, 0, 5, 0, 0, 2, 6, 4, 3, 1, 0, 4, 0, 5, 5, 1, 1, 0, 6, 6, 4, 3, 3, 0, 2, 1, 0, 1, 1, 3, 2, 5, 6, 6, 3, 6, 4, 1] := by
  exact certifiedToList 7 53 Factor103.F [1, 0, 5, 0, 1, 0, 5, 4, 3, 0, 5, 3, 4, 0, 0, 5, 6, 0, 5, 0, 0, 2, 6, 4, 3, 1, 0, 4, 0, 5, 5, 1, 1, 0, 6, 6, 4, 3, 3, 0, 2, 1, 0, 1, 1, 3, 2, 5, 6, 6, 3, 6, 4, 1] (by decide) (by decide) Factor103.certified
theorem product3 : factorsProduct 7 [[5, 1], [5, 1], [2, 0, 1, 5, 6, 6, 6, 6, 6, 1], [1, 0, 5, 0, 1, 0, 5, 4, 3, 0, 5, 3, 4, 0, 0, 5, 6, 0, 5, 0, 0, 2, 6, 4, 3, 1, 0, 4, 0, 5, 5, 1, 1, 0, 6, 6, 4, 3, 3, 0, 2, 1, 0, 1, 1, 3, 2, 5, 6, 6, 3, 6, 4, 1]] = RowsP7.row64 := by
  decide

theorem order : Irreducible (pascal ℚ 64).charpoly := by
  apply certifyOrderOfFactors 64 (by decide) [(2, [[1, 1], [1, 0, 0, 0, 0, 0, 1, 1], [1, 1, 0, 1, 0, 0, 1, 1], [1, 1, 0, 0, 1, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 0, 1, 1, 1], [1, 1, 1, 1, 0, 1, 1, 1], [1, 0, 0, 0, 1, 1, 1, 1], [1, 1, 1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 1, 1, 1, 1]]), (3, [[2, 2, 0, 1], [2, 2, 0, 2, 0, 0, 1, 2, 0, 0, 1, 0, 1], [1, 1, 0, 0, 2, 0, 0, 2, 2, 1, 0, 0, 0, 1, 1], [1, 0, 1, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 2, 1, 1]]), (7, [[5, 1], [5, 1], [2, 0, 1, 5, 6, 6, 6, 6, 6, 1], [1, 0, 5, 0, 1, 0, 5, 4, 3, 0, 5, 3, 4, 0, 0, 5, 6, 0, 5, 0, 0, 2, 6, 4, 3, 1, 0, 4, 0, 5, 5, 1, 1, 0, 6, 6, 4, 3, 3, 0, 2, 1, 0, 1, 1, 3, 2, 5, 6, 6, 3, 6, 4, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 64 2 _ _ RowsP2.rowChecked64 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
      · exact factor1_6
      · exact factor1_7
      · exact factor1_8
      · exact factor1_9
      · exact factor1_10
    · refine ⟨by norm_num, ?_, certifyReduction 64 3 _ _ RowsP3.rowChecked64 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
    · refine ⟨by norm_num, ?_, certifyReduction 64 7 _ _ RowsP7.rowChecked64 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
  · decide

end ShiftedPascal.Order64
