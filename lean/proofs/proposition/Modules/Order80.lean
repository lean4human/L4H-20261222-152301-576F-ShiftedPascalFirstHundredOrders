import Factors56
import Factors57
import PackedAssembly
import RowsP2
import RowsP3
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order80

theorem factor1_1 : (asPoly 2 [1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1]).natDegree = deg [1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1] := by
  exact certifiedToList 2 33 Factor168.F [1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1] (by decide) (by decide) Factor168.certified
theorem factor1_4 : (asPoly 2 [1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1]).natDegree = deg [1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1] := by
  exact certifiedToList 2 33 Factor169.F [1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1] (by decide) (by decide) Factor169.certified
theorem product1 : factorsProduct 2 [[1, 1, 0, 1], [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1], [1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1], [1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1]] = RowsP2.row80 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 2, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 0, 0, 0, 1]) ∧ (asPoly 3 [1, 2, 0, 0, 0, 1]).natDegree = deg [1, 2, 0, 0, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 0, 0, 0, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 2, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 0, 0, 0, 1]) ∧ (asPoly 3 [2, 2, 0, 0, 0, 1]).natDegree = deg [2, 2, 0, 0, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 0, 0, 0, 1] (by decide)
theorem factor2_3 : (asPoly 3 [2, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1, 0, 0, 1]) ∧ (asPoly 3 [2, 1, 1, 0, 0, 1]).natDegree = deg [2, 1, 1, 0, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 1, 0, 0, 1] (by decide)
theorem factor2_4 : (asPoly 3 [1, 1, 2, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 2, 0, 0, 1]) ∧ (asPoly 3 [1, 1, 2, 0, 0, 1]).natDegree = deg [1, 1, 2, 0, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 2, 0, 0, 1] (by decide)
theorem factor2_5 : (asPoly 3 [1, 1, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 0, 1, 0, 1]) ∧ (asPoly 3 [1, 1, 0, 1, 0, 1]).natDegree = deg [1, 1, 0, 1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 0, 1, 0, 1] (by decide)
theorem factor2_6 : (asPoly 3 [2, 1, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 0, 1, 0, 1]) ∧ (asPoly 3 [2, 1, 0, 1, 0, 1]).natDegree = deg [2, 1, 0, 1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 0, 1, 0, 1] (by decide)
theorem factor2_7 : (asPoly 3 [2, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 1, 1, 0, 1]) ∧ (asPoly 3 [2, 0, 1, 1, 0, 1]).natDegree = deg [2, 0, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 0, 1, 1, 0, 1] (by decide)
theorem factor2_8 : (asPoly 3 [2, 2, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1, 1, 0, 1]) ∧ (asPoly 3 [2, 2, 1, 1, 0, 1]).natDegree = deg [2, 2, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 1, 1, 0, 1] (by decide)
theorem factor2_9 : (asPoly 3 [1, 0, 2, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 2, 1, 0, 1]) ∧ (asPoly 3 [1, 0, 2, 1, 0, 1]).natDegree = deg [1, 0, 2, 1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 2, 1, 0, 1] (by decide)
theorem factor2_10 : (asPoly 3 [1, 2, 2, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 2, 1, 0, 1]) ∧ (asPoly 3 [1, 2, 2, 1, 0, 1]).natDegree = deg [1, 2, 2, 1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 2, 1, 0, 1] (by decide)
theorem factor2_11 : (asPoly 3 [1, 0, 1, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 1, 2, 0, 1]) ∧ (asPoly 3 [1, 0, 1, 2, 0, 1]).natDegree = deg [1, 0, 1, 2, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 1, 2, 0, 1] (by decide)
theorem factor2_12 : (asPoly 3 [2, 1, 1, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1, 2, 0, 1]) ∧ (asPoly 3 [2, 1, 1, 2, 0, 1]).natDegree = deg [2, 1, 1, 2, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 1, 2, 0, 1] (by decide)
theorem factor2_13 : (asPoly 3 [2, 2, 1, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1, 2, 0, 1]) ∧ (asPoly 3 [2, 2, 1, 2, 0, 1]).natDegree = deg [2, 2, 1, 2, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 1, 2, 0, 1] (by decide)
theorem factor2_14 : (asPoly 3 [2, 0, 2, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 2, 2, 0, 1]) ∧ (asPoly 3 [2, 0, 2, 2, 0, 1]).natDegree = deg [2, 0, 2, 2, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 0, 2, 2, 0, 1] (by decide)
theorem factor2_15 : (asPoly 3 [1, 1, 2, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 2, 2, 0, 1]) ∧ (asPoly 3 [1, 1, 2, 2, 0, 1]).natDegree = deg [1, 1, 2, 2, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 2, 2, 0, 1] (by decide)
theorem factor2_16 : (asPoly 3 [1, 2, 2, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 2, 2, 0, 1]) ∧ (asPoly 3 [1, 2, 2, 2, 0, 1]).natDegree = deg [1, 2, 2, 2, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 2, 2, 0, 1] (by decide)
theorem product2 : factorsProduct 3 [[1, 2, 0, 0, 0, 1], [2, 2, 0, 0, 0, 1], [2, 1, 1, 0, 0, 1], [1, 1, 2, 0, 0, 1], [1, 1, 0, 1, 0, 1], [2, 1, 0, 1, 0, 1], [2, 0, 1, 1, 0, 1], [2, 2, 1, 1, 0, 1], [1, 0, 2, 1, 0, 1], [1, 2, 2, 1, 0, 1], [1, 0, 1, 2, 0, 1], [2, 1, 1, 2, 0, 1], [2, 2, 1, 2, 0, 1], [2, 0, 2, 2, 0, 1], [1, 1, 2, 2, 0, 1], [1, 2, 2, 2, 0, 1]] = RowsP3.row80 := by
  decide

theorem order : Irreducible (pascal ℚ 80).charpoly := by
  apply certifyOrderOfFactors 80 (by decide) [(2, [[1, 1, 0, 1], [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1], [1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1], [1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1]]), (3, [[1, 2, 0, 0, 0, 1], [2, 2, 0, 0, 0, 1], [2, 1, 1, 0, 0, 1], [1, 1, 2, 0, 0, 1], [1, 1, 0, 1, 0, 1], [2, 1, 0, 1, 0, 1], [2, 0, 1, 1, 0, 1], [2, 2, 1, 1, 0, 1], [1, 0, 2, 1, 0, 1], [1, 2, 2, 1, 0, 1], [1, 0, 1, 2, 0, 1], [2, 1, 1, 2, 0, 1], [2, 2, 1, 2, 0, 1], [2, 0, 2, 2, 0, 1], [1, 1, 2, 2, 0, 1], [1, 2, 2, 2, 0, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 80 2 _ _ RowsP2.rowChecked80 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
    · refine ⟨by norm_num, ?_, certifyReduction 80 3 _ _ RowsP3.rowChecked80 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
      · exact factor2_6
      · exact factor2_7
      · exact factor2_8
      · exact factor2_9
      · exact factor2_10
      · exact factor2_11
      · exact factor2_12
      · exact factor2_13
      · exact factor2_14
      · exact factor2_15
      · exact factor2_16
  · decide

end ShiftedPascal.Order80
