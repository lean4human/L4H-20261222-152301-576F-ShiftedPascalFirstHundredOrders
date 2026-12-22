import RepairP11Order46Line113
import Factors15
import Factors16
import PackedAssembly
import RowsP11
import RowsP2
import RowsP3
import RowsP5
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order46

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 0, 1, 0, 0, 1]).natDegree = deg [1, 0, 1, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 0, 0, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 0, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 0, 1]).natDegree = deg [1, 0, 0, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 0, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 0, 1]).natDegree = deg [1, 1, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 1, 0, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1]).natDegree = deg [1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] (by decide)
theorem factor1_6 : (asPoly 2 [1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1]).natDegree = deg [1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1] (by decide)
theorem factor1_7 : (asPoly 2 [1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1]).natDegree = deg [1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1] (by decide)
theorem product1 : factorsProduct 2 [[1, 1], [1, 0, 1, 0, 0, 1], [1, 0, 0, 1, 0, 1], [1, 1, 1, 1, 0, 1], [1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1], [1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1]] = RowsP2.row46 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1]) ∧ (asPoly 3 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 1, 1]) ∧ (asPoly 3 [1, 2, 1, 1]).natDegree = deg [1, 2, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 1, 1] (by decide)
theorem factor2_3 : (asPoly 3 [2, 1, 1, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1, 2, 1]) ∧ (asPoly 3 [2, 1, 1, 2, 1]).natDegree = deg [2, 1, 1, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 1, 2, 1] (by decide)
theorem factor2_4 : (asPoly 3 [1, 0, 1, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 1, 2, 2, 1]) ∧ (asPoly 3 [1, 0, 1, 2, 2, 1]).natDegree = deg [1, 0, 1, 2, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 1, 2, 2, 1] (by decide)
theorem factor2_5 : (asPoly 3 [2, 0, 1, 2, 1, 1, 0, 0, 1, 1, 2, 2, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 1, 2, 1, 1, 0, 0, 1, 1, 2, 2, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 2, 1, 1]) ∧ (asPoly 3 [2, 0, 1, 2, 1, 1, 0, 0, 1, 1, 2, 2, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 2, 1, 1]).natDegree = deg [2, 0, 1, 2, 1, 1, 0, 0, 1, 1, 2, 2, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 2, 1, 1] := by
  exact certifiedToList 3 32 Factor44.F [2, 0, 1, 2, 1, 1, 0, 0, 1, 1, 2, 2, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 2, 1, 1] (by decide) (by decide) Factor44.certified
theorem product2 : factorsProduct 3 [[1, 1], [1, 1], [1, 2, 1, 1], [2, 1, 1, 2, 1], [1, 0, 1, 2, 2, 1], [2, 0, 1, 2, 1, 1, 0, 0, 1, 1, 2, 2, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 2, 1, 1]] = RowsP3.row46 := by
  decide

theorem factor3_1 : (asPoly 5 [4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 1]) ∧ (asPoly 5 [4, 1]).natDegree = deg [4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 1] (by decide)
theorem factor3_2 : (asPoly 5 [3, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 1]) ∧ (asPoly 5 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 1] (by decide)
theorem factor3_3 : (asPoly 5 [3, 3, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 3, 0, 1]) ∧ (asPoly 5 [3, 3, 0, 1]).natDegree = deg [3, 3, 0, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 3, 0, 1] (by decide)
theorem factor3_4 : (asPoly 5 [2, 1, 2, 3, 0, 1, 1, 0, 0, 4, 2, 3, 3, 0, 3, 0, 1, 1, 1, 0, 1, 1, 4, 1, 2, 1, 1, 3, 0, 4, 4, 4, 3, 0, 4, 2, 0, 2, 4, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 1, 2, 3, 0, 1, 1, 0, 0, 4, 2, 3, 3, 0, 3, 0, 1, 1, 1, 0, 1, 1, 4, 1, 2, 1, 1, 3, 0, 4, 4, 4, 3, 0, 4, 2, 0, 2, 4, 4, 1]) ∧ (asPoly 5 [2, 1, 2, 3, 0, 1, 1, 0, 0, 4, 2, 3, 3, 0, 3, 0, 1, 1, 1, 0, 1, 1, 4, 1, 2, 1, 1, 3, 0, 4, 4, 4, 3, 0, 4, 2, 0, 2, 4, 4, 1]).natDegree = deg [2, 1, 2, 3, 0, 1, 1, 0, 0, 4, 2, 3, 3, 0, 3, 0, 1, 1, 1, 0, 1, 1, 4, 1, 2, 1, 1, 3, 0, 4, 4, 4, 3, 0, 4, 2, 0, 2, 4, 4, 1] := by
  exact certifiedToList 5 40 Factor45.F [2, 1, 2, 3, 0, 1, 1, 0, 0, 4, 2, 3, 3, 0, 3, 0, 1, 1, 1, 0, 1, 1, 4, 1, 2, 1, 1, 3, 0, 4, 4, 4, 3, 0, 4, 2, 0, 2, 4, 4, 1] (by decide) (by decide) Factor45.certified
theorem product3 : factorsProduct 5 [[4, 1], [3, 1], [3, 1], [3, 3, 0, 1], [2, 1, 2, 3, 0, 1, 1, 0, 0, 4, 2, 3, 3, 0, 3, 0, 1, 1, 1, 0, 1, 1, 4, 1, 2, 1, 1, 3, 0, 4, 4, 4, 3, 0, 4, 2, 0, 2, 4, 4, 1]] = RowsP5.row46 := by
  decide

theorem factor4_1 : (asPoly 7 [1, 1]).Monic ∧
    Irreducible (asPoly 7 [1, 1]) ∧ (asPoly 7 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [1, 1] (by decide)
theorem factor4_2 : (asPoly 7 [6, 1]).Monic ∧
    Irreducible (asPoly 7 [6, 1]) ∧ (asPoly 7 [6, 1]).natDegree = deg [6, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [6, 1] (by decide)
theorem factor4_3 : (asPoly 7 [2, 0, 1]).Monic ∧
    Irreducible (asPoly 7 [2, 0, 1]) ∧ (asPoly 7 [2, 0, 1]).natDegree = deg [2, 0, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [2, 0, 1] (by decide)
theorem factor4_4 : (asPoly 7 [3, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 0, 6, 5, 6, 0, 2, 3, 4, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 0, 6, 5, 6, 0, 2, 3, 4, 1]) ∧ (asPoly 7 [3, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 0, 6, 5, 6, 0, 2, 3, 4, 1]).natDegree = deg [3, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 0, 6, 5, 6, 0, 2, 3, 4, 1] := by
  exact certifiedToList 7 42 Factor46.F [3, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 0, 6, 5, 6, 0, 2, 3, 4, 1] (by decide) (by decide) Factor46.certified
theorem product4 : factorsProduct 7 [[1, 1], [6, 1], [2, 0, 1], [3, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 0, 6, 5, 6, 0, 2, 3, 4, 1]] = RowsP7.row46 := by
  decide

theorem factor5_1 : (asPoly 11 [8, 10, 1]).Monic ∧
    Irreducible (asPoly 11 [8, 10, 1]) ∧ (asPoly 11 [8, 10, 1]).natDegree = deg [8, 10, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [8, 10, 1] (by decide)
theorem factor5_2 : (asPoly 11 [1, 4, 7, 4, 10, 1]).Monic ∧
    Irreducible (asPoly 11 [1, 4, 7, 4, 10, 1]) ∧ (asPoly 11 [1, 4, 7, 4, 10, 1]).natDegree = deg [1, 4, 7, 4, 10, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [1, 4, 7, 4, 10, 1] (by decide)
theorem factor5_3 : (asPoly 11 [1, 2, 3, 8, 1, 7, 4, 3, 2, 1, 7, 10, 8, 2, 1]).Monic ∧
    Irreducible (asPoly 11 [1, 2, 3, 8, 1, 7, 4, 3, 2, 1, 7, 10, 8, 2, 1]) ∧ (asPoly 11 [1, 2, 3, 8, 1, 7, 4, 3, 2, 1, 7, 10, 8, 2, 1]).natDegree = deg [1, 2, 3, 8, 1, 7, 4, 3, 2, 1, 7, 10, 8, 2, 1] := by

  exact certifiedToList 11 14 RepairP11Order46Line113.F [1, 2, 3, 8, 1, 7, 4, 3, 2, 1, 7, 10, 8, 2, 1] (by decide) (by decide) RepairP11Order46Line113.certified
theorem factor5_4 : (asPoly 11 [7, 6, 10, 8, 7, 4, 6, 4, 1, 4, 7, 6, 0, 4, 2, 0, 9, 10, 3, 0, 1, 9, 3, 6, 8, 1]).Monic ∧
    Irreducible (asPoly 11 [7, 6, 10, 8, 7, 4, 6, 4, 1, 4, 7, 6, 0, 4, 2, 0, 9, 10, 3, 0, 1, 9, 3, 6, 8, 1]) ∧ (asPoly 11 [7, 6, 10, 8, 7, 4, 6, 4, 1, 4, 7, 6, 0, 4, 2, 0, 9, 10, 3, 0, 1, 9, 3, 6, 8, 1]).natDegree = deg [7, 6, 10, 8, 7, 4, 6, 4, 1, 4, 7, 6, 0, 4, 2, 0, 9, 10, 3, 0, 1, 9, 3, 6, 8, 1] := by
  exact certifiedToList 11 25 Factor47.F [7, 6, 10, 8, 7, 4, 6, 4, 1, 4, 7, 6, 0, 4, 2, 0, 9, 10, 3, 0, 1, 9, 3, 6, 8, 1] (by decide) (by decide) Factor47.certified
theorem product5 : factorsProduct 11 [[8, 10, 1], [1, 4, 7, 4, 10, 1], [1, 2, 3, 8, 1, 7, 4, 3, 2, 1, 7, 10, 8, 2, 1], [7, 6, 10, 8, 7, 4, 6, 4, 1, 4, 7, 6, 0, 4, 2, 0, 9, 10, 3, 0, 1, 9, 3, 6, 8, 1]] = RowsP11.row46 := by
  decide

theorem order : Irreducible (pascal ℚ 46).charpoly := by
  apply certifyOrderOfFactors 46 (by decide) [(2, [[1, 1], [1, 0, 1, 0, 0, 1], [1, 0, 0, 1, 0, 1], [1, 1, 1, 1, 0, 1], [1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1], [1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1]]), (3, [[1, 1], [1, 1], [1, 2, 1, 1], [2, 1, 1, 2, 1], [1, 0, 1, 2, 2, 1], [2, 0, 1, 2, 1, 1, 0, 0, 1, 1, 2, 2, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 2, 1, 1]]), (5, [[4, 1], [3, 1], [3, 1], [3, 3, 0, 1], [2, 1, 2, 3, 0, 1, 1, 0, 0, 4, 2, 3, 3, 0, 3, 0, 1, 1, 1, 0, 1, 1, 4, 1, 2, 1, 1, 3, 0, 4, 4, 4, 3, 0, 4, 2, 0, 2, 4, 4, 1]]), (7, [[1, 1], [6, 1], [2, 0, 1], [3, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 4, 3, 2, 4, 3, 0, 6, 2, 1, 1, 0, 5, 0, 6, 5, 6, 0, 2, 3, 4, 1]]), (11, [[8, 10, 1], [1, 4, 7, 4, 10, 1], [1, 2, 3, 8, 1, 7, 4, 3, 2, 1, 7, 10, 8, 2, 1], [7, 6, 10, 8, 7, 4, 6, 4, 1, 4, 7, 6, 0, 4, 2, 0, 9, 10, 3, 0, 1, 9, 3, 6, 8, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 46 2 _ _ RowsP2.rowChecked46 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
      · exact factor1_6
      · exact factor1_7
    · refine ⟨by norm_num, ?_, certifyReduction 46 3 _ _ RowsP3.rowChecked46 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
    · refine ⟨by norm_num, ?_, certifyReduction 46 5 _ _ RowsP5.rowChecked46 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
    · refine ⟨by norm_num, ?_, certifyReduction 46 7 _ _ RowsP7.rowChecked46 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
      · exact factor4_4
    · refine ⟨by norm_num, ?_, certifyReduction 46 11 _ _ RowsP11.rowChecked46 product5⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor5_1
      · exact factor5_2
      · exact factor5_3
      · exact factor5_4
  · decide

end ShiftedPascal.Order46
