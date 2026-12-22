import RepairP41Order49Line72
import RepairP41Order49Line76
import RepairP41Order49Line80
import RepairP41Order49Line84
import Factors18
import Factors19
import Factors20
import PackedAssembly
import RowsP11
import RowsP2
import RowsP3
import RowsP41
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order49

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1]).natDegree = deg [1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 1, 1]).natDegree = deg [1, 1, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 1]).natDegree = deg [1, 1, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 1, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 0, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1, 1, 1]).natDegree = deg [1, 0, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1, 1, 1] (by decide)
theorem factor1_6 : (asPoly 2 [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1]).natDegree = deg [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1] := by
  exact certifiedToList 2 15 Factor54.F [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1] (by decide) (by decide) Factor54.certified
theorem factor1_7 : (asPoly 2 [1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1]).natDegree = deg [1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1] := by
  exact certifiedToList 2 15 Factor55.F [1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1] (by decide) (by decide) Factor55.certified
theorem product1 : factorsProduct 2 [[1, 1], [1, 0, 1, 1], [1, 1, 1, 0, 1, 1], [1, 1, 0, 1, 1, 1], [1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1]] = RowsP2.row49 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1]) ∧ (asPoly 3 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 0, 1]) ∧ (asPoly 3 [2, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 0, 1]).natDegree = deg [2, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 0, 1] := by
  exact certifiedToList 3 18 Factor56.F [2, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 0, 1] (by decide) (by decide) Factor56.certified
theorem factor2_3 : (asPoly 3 [1, 2, 2, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 2, 2, 0, 0, 1, 0, 2, 0, 1, 0, 1, 2, 2, 0, 1, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 2, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 2, 2, 0, 0, 1, 0, 2, 0, 1, 0, 1, 2, 2, 0, 1, 2, 1, 1]) ∧ (asPoly 3 [1, 2, 2, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 2, 2, 0, 0, 1, 0, 2, 0, 1, 0, 1, 2, 2, 0, 1, 2, 1, 1]).natDegree = deg [1, 2, 2, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 2, 2, 0, 0, 1, 0, 2, 0, 1, 0, 1, 2, 2, 0, 1, 2, 1, 1] := by
  exact certifiedToList 3 30 Factor57.F [1, 2, 2, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 2, 2, 0, 0, 1, 0, 2, 0, 1, 0, 1, 2, 2, 0, 1, 2, 1, 1] (by decide) (by decide) Factor57.certified
theorem product2 : factorsProduct 3 [[1, 1], [2, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 0, 1], [1, 2, 2, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 2, 2, 0, 0, 1, 0, 2, 0, 1, 0, 1, 2, 2, 0, 1, 2, 1, 1]] = RowsP3.row49 := by
  decide

theorem factor3_1 : (asPoly 11 [5, 1]).Monic ∧
    Irreducible (asPoly 11 [5, 1]) ∧ (asPoly 11 [5, 1]).natDegree = deg [5, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [5, 1] (by decide)
theorem factor3_2 : (asPoly 11 [9, 1]).Monic ∧
    Irreducible (asPoly 11 [9, 1]) ∧ (asPoly 11 [9, 1]).natDegree = deg [9, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [9, 1] (by decide)
theorem factor3_3 : (asPoly 11 [10, 8, 8, 6, 8, 5, 4, 7, 7, 6, 8, 7, 7, 5, 6, 6, 7, 6, 7, 10, 7, 2, 3, 3, 0, 6, 7, 7, 2, 4, 8, 5, 10, 2, 7, 4, 0, 6, 8, 7, 4, 3, 9, 3, 3, 8, 4, 1]).Monic ∧
    Irreducible (asPoly 11 [10, 8, 8, 6, 8, 5, 4, 7, 7, 6, 8, 7, 7, 5, 6, 6, 7, 6, 7, 10, 7, 2, 3, 3, 0, 6, 7, 7, 2, 4, 8, 5, 10, 2, 7, 4, 0, 6, 8, 7, 4, 3, 9, 3, 3, 8, 4, 1]) ∧ (asPoly 11 [10, 8, 8, 6, 8, 5, 4, 7, 7, 6, 8, 7, 7, 5, 6, 6, 7, 6, 7, 10, 7, 2, 3, 3, 0, 6, 7, 7, 2, 4, 8, 5, 10, 2, 7, 4, 0, 6, 8, 7, 4, 3, 9, 3, 3, 8, 4, 1]).natDegree = deg [10, 8, 8, 6, 8, 5, 4, 7, 7, 6, 8, 7, 7, 5, 6, 6, 7, 6, 7, 10, 7, 2, 3, 3, 0, 6, 7, 7, 2, 4, 8, 5, 10, 2, 7, 4, 0, 6, 8, 7, 4, 3, 9, 3, 3, 8, 4, 1] := by
  exact certifiedToList 11 47 Factor58.F [10, 8, 8, 6, 8, 5, 4, 7, 7, 6, 8, 7, 7, 5, 6, 6, 7, 6, 7, 10, 7, 2, 3, 3, 0, 6, 7, 7, 2, 4, 8, 5, 10, 2, 7, 4, 0, 6, 8, 7, 4, 3, 9, 3, 3, 8, 4, 1] (by decide) (by decide) Factor58.certified
theorem product3 : factorsProduct 11 [[5, 1], [9, 1], [10, 8, 8, 6, 8, 5, 4, 7, 7, 6, 8, 7, 7, 5, 6, 6, 7, 6, 7, 10, 7, 2, 3, 3, 0, 6, 7, 7, 2, 4, 8, 5, 10, 2, 7, 4, 0, 6, 8, 7, 4, 3, 9, 3, 3, 8, 4, 1]] = RowsP11.row49 := by
  decide

theorem factor4_1 : (asPoly 41 [16, 7, 1]).Monic ∧
    Irreducible (asPoly 41 [16, 7, 1]) ∧ (asPoly 41 [16, 7, 1]).natDegree = deg [16, 7, 1] := by

  exact certifiedToList 41 2 RepairP41Order49Line72.F [16, 7, 1] (by decide) (by decide) RepairP41Order49Line72.certified
theorem factor4_2 : (asPoly 41 [15, 38, 24, 8, 1]).Monic ∧
    Irreducible (asPoly 41 [15, 38, 24, 8, 1]) ∧ (asPoly 41 [15, 38, 24, 8, 1]).natDegree = deg [15, 38, 24, 8, 1] := by

  exact certifiedToList 41 4 RepairP41Order49Line76.F [15, 38, 24, 8, 1] (by decide) (by decide) RepairP41Order49Line76.certified
theorem factor4_3 : (asPoly 41 [24, 40, 32, 0, 26, 1, 16, 29, 32, 29, 1]).Monic ∧
    Irreducible (asPoly 41 [24, 40, 32, 0, 26, 1, 16, 29, 32, 29, 1]) ∧ (asPoly 41 [24, 40, 32, 0, 26, 1, 16, 29, 32, 29, 1]).natDegree = deg [24, 40, 32, 0, 26, 1, 16, 29, 32, 29, 1] := by

  exact certifiedToList 41 10 RepairP41Order49Line80.F [24, 40, 32, 0, 26, 1, 16, 29, 32, 29, 1] (by decide) (by decide) RepairP41Order49Line80.certified
theorem factor4_4 : (asPoly 41 [6, 27, 3, 26, 0, 27, 33, 8, 7, 18, 32, 35, 15, 1]).Monic ∧
    Irreducible (asPoly 41 [6, 27, 3, 26, 0, 27, 33, 8, 7, 18, 32, 35, 15, 1]) ∧ (asPoly 41 [6, 27, 3, 26, 0, 27, 33, 8, 7, 18, 32, 35, 15, 1]).natDegree = deg [6, 27, 3, 26, 0, 27, 33, 8, 7, 18, 32, 35, 15, 1] := by

  exact certifiedToList 41 13 RepairP41Order49Line84.F [6, 27, 3, 26, 0, 27, 33, 8, 7, 18, 32, 35, 15, 1] (by decide) (by decide) RepairP41Order49Line84.certified
theorem factor4_5 : (asPoly 41 [14, 13, 3, 18, 19, 30, 26, 31, 20, 9, 17, 36, 37, 1, 25, 19, 20, 12, 12, 28, 1]).Monic ∧
    Irreducible (asPoly 41 [14, 13, 3, 18, 19, 30, 26, 31, 20, 9, 17, 36, 37, 1, 25, 19, 20, 12, 12, 28, 1]) ∧ (asPoly 41 [14, 13, 3, 18, 19, 30, 26, 31, 20, 9, 17, 36, 37, 1, 25, 19, 20, 12, 12, 28, 1]).natDegree = deg [14, 13, 3, 18, 19, 30, 26, 31, 20, 9, 17, 36, 37, 1, 25, 19, 20, 12, 12, 28, 1] := by
  exact certifiedToList 41 20 Factor59.F [14, 13, 3, 18, 19, 30, 26, 31, 20, 9, 17, 36, 37, 1, 25, 19, 20, 12, 12, 28, 1] (by decide) (by decide) Factor59.certified
theorem product4 : factorsProduct 41 [[16, 7, 1], [15, 38, 24, 8, 1], [24, 40, 32, 0, 26, 1, 16, 29, 32, 29, 1], [6, 27, 3, 26, 0, 27, 33, 8, 7, 18, 32, 35, 15, 1], [14, 13, 3, 18, 19, 30, 26, 31, 20, 9, 17, 36, 37, 1, 25, 19, 20, 12, 12, 28, 1]] = RowsP41.row49 := by
  decide

theorem order : Irreducible (pascal ℚ 49).charpoly := by
  apply certifyOrderOfFactors 49 (by decide) [(2, [[1, 1], [1, 0, 1, 1], [1, 1, 1, 0, 1, 1], [1, 1, 0, 1, 1, 1], [1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1]]), (3, [[1, 1], [2, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 0, 1], [1, 2, 2, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 2, 2, 0, 0, 1, 0, 2, 0, 1, 0, 1, 2, 2, 0, 1, 2, 1, 1]]), (11, [[5, 1], [9, 1], [10, 8, 8, 6, 8, 5, 4, 7, 7, 6, 8, 7, 7, 5, 6, 6, 7, 6, 7, 10, 7, 2, 3, 3, 0, 6, 7, 7, 2, 4, 8, 5, 10, 2, 7, 4, 0, 6, 8, 7, 4, 3, 9, 3, 3, 8, 4, 1]]), (41, [[16, 7, 1], [15, 38, 24, 8, 1], [24, 40, 32, 0, 26, 1, 16, 29, 32, 29, 1], [6, 27, 3, 26, 0, 27, 33, 8, 7, 18, 32, 35, 15, 1], [14, 13, 3, 18, 19, 30, 26, 31, 20, 9, 17, 36, 37, 1, 25, 19, 20, 12, 12, 28, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 49 2 _ _ RowsP2.rowChecked49 product1⟩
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
    · refine ⟨by norm_num, ?_, certifyReduction 49 3 _ _ RowsP3.rowChecked49 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
    · refine ⟨by norm_num, ?_, certifyReduction 49 11 _ _ RowsP11.rowChecked49 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
    · refine ⟨by norm_num, ?_, certifyReduction 49 41 _ _ RowsP41.rowChecked49 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
      · exact factor4_4
      · exact factor4_5
  · decide

end ShiftedPascal.Order49
