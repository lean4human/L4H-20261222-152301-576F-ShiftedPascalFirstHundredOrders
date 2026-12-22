import Factors42
import Factors43
import Factors44
import PackedAssembly
import RowsP11
import RowsP2
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order72

theorem factor1_1 : (asPoly 2 [1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1]) ∧ (asPoly 2 [1, 1, 1]).natDegree = deg [1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]).natDegree = deg [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1]).natDegree = deg [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1]).natDegree = deg [1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]).natDegree = deg [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] (by decide)
theorem factor1_6 : (asPoly 2 [1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]).natDegree = deg [1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] (by decide)
theorem product1 : factorsProduct 2 [[1, 1, 1], [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1], [1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1], [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1], [1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]] = RowsP2.row72 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1]) ∧ (asPoly 3 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 0, 0, 0, 2, 1, 2, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 0, 0, 2, 1, 2, 2, 1, 1]) ∧ (asPoly 3 [1, 0, 0, 0, 2, 1, 2, 2, 1, 1]).natDegree = deg [1, 0, 0, 0, 2, 1, 2, 2, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 0, 0, 2, 1, 2, 2, 1, 1] (by decide)
theorem factor2_3 : (asPoly 3 [2, 2, 1, 0, 2, 0, 2, 0, 1, 2, 1, 0, 2, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1, 0, 2, 0, 2, 0, 1, 2, 1, 0, 2, 1, 0, 1]) ∧ (asPoly 3 [2, 2, 1, 0, 2, 0, 2, 0, 1, 2, 1, 0, 2, 1, 0, 1]).natDegree = deg [2, 2, 1, 0, 2, 0, 2, 0, 1, 2, 1, 0, 2, 1, 0, 1] := by
  exact certifiedToList 3 15 Factor126.F [2, 2, 1, 0, 2, 0, 2, 0, 1, 2, 1, 0, 2, 1, 0, 1] (by decide) (by decide) Factor126.certified
theorem factor2_4 : (asPoly 3 [2, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 1, 1, 1, 0, 2, 1, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 1, 1, 1, 0, 2, 1, 0, 1, 1, 1]) ∧ (asPoly 3 [2, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 1, 1, 1, 0, 2, 1, 0, 1, 1, 1]).natDegree = deg [2, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 1, 1, 1, 0, 2, 1, 0, 1, 1, 1] := by
  exact certifiedToList 3 20 Factor127.F [2, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 1, 1, 1, 0, 2, 1, 0, 1, 1, 1] (by decide) (by decide) Factor127.certified
theorem factor2_5 : (asPoly 3 [1, 2, 0, 2, 2, 0, 1, 0, 2, 2, 0, 0, 1, 1, 0, 0, 2, 1, 1, 1, 2, 0, 1, 1, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 0, 2, 2, 0, 1, 0, 2, 2, 0, 0, 1, 1, 0, 0, 2, 1, 1, 1, 2, 0, 1, 1, 0, 2, 1]) ∧ (asPoly 3 [1, 2, 0, 2, 2, 0, 1, 0, 2, 2, 0, 0, 1, 1, 0, 0, 2, 1, 1, 1, 2, 0, 1, 1, 0, 2, 1]).natDegree = deg [1, 2, 0, 2, 2, 0, 1, 0, 2, 2, 0, 0, 1, 1, 0, 0, 2, 1, 1, 1, 2, 0, 1, 1, 0, 2, 1] := by
  exact certifiedToList 3 26 Factor128.F [1, 2, 0, 2, 2, 0, 1, 0, 2, 2, 0, 0, 1, 1, 0, 0, 2, 1, 1, 1, 2, 0, 1, 1, 0, 2, 1] (by decide) (by decide) Factor128.certified
theorem product2 : factorsProduct 3 [[1, 1], [1, 1], [1, 0, 0, 0, 2, 1, 2, 2, 1, 1], [2, 2, 1, 0, 2, 0, 2, 0, 1, 2, 1, 0, 2, 1, 0, 1], [2, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 1, 1, 1, 0, 2, 1, 0, 1, 1, 1], [1, 2, 0, 2, 2, 0, 1, 0, 2, 2, 0, 0, 1, 1, 0, 0, 2, 1, 1, 1, 2, 0, 1, 1, 0, 2, 1]] = RowsP3.row72 := by
  decide

theorem factor3_1 : (asPoly 5 [4, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 1, 1, 1]) ∧ (asPoly 5 [4, 1, 1, 1]).natDegree = deg [4, 1, 1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 1, 1, 1] (by decide)
theorem factor3_2 : (asPoly 5 [4, 2, 0, 1, 2, 3, 3, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 2, 0, 1, 2, 3, 3, 0, 1]) ∧ (asPoly 5 [4, 2, 0, 1, 2, 3, 3, 0, 1]).natDegree = deg [4, 2, 0, 1, 2, 3, 3, 0, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 2, 0, 1, 2, 3, 3, 0, 1] (by decide)
theorem factor3_3 : (asPoly 5 [4, 2, 3, 2, 3, 3, 2, 4, 3, 1, 0, 4, 2, 4, 3, 3, 2, 3, 3, 4, 2, 2, 2, 3, 3, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 2, 3, 2, 3, 3, 2, 4, 3, 1, 0, 4, 2, 4, 3, 3, 2, 3, 3, 4, 2, 2, 2, 3, 3, 0, 0, 1]) ∧ (asPoly 5 [4, 2, 3, 2, 3, 3, 2, 4, 3, 1, 0, 4, 2, 4, 3, 3, 2, 3, 3, 4, 2, 2, 2, 3, 3, 0, 0, 1]).natDegree = deg [4, 2, 3, 2, 3, 3, 2, 4, 3, 1, 0, 4, 2, 4, 3, 3, 2, 3, 3, 4, 2, 2, 2, 3, 3, 0, 0, 1] := by
  exact certifiedToList 5 27 Factor129.F [4, 2, 3, 2, 3, 3, 2, 4, 3, 1, 0, 4, 2, 4, 3, 3, 2, 3, 3, 4, 2, 2, 2, 3, 3, 0, 0, 1] (by decide) (by decide) Factor129.certified
theorem factor3_4 : (asPoly 5 [4, 0, 4, 0, 4, 4, 0, 2, 2, 4, 2, 3, 3, 3, 1, 4, 1, 1, 1, 1, 4, 3, 3, 1, 3, 2, 1, 4, 3, 0, 1, 2, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 0, 4, 0, 4, 4, 0, 2, 2, 4, 2, 3, 3, 3, 1, 4, 1, 1, 1, 1, 4, 3, 3, 1, 3, 2, 1, 4, 3, 0, 1, 2, 1, 1, 1]) ∧ (asPoly 5 [4, 0, 4, 0, 4, 4, 0, 2, 2, 4, 2, 3, 3, 3, 1, 4, 1, 1, 1, 1, 4, 3, 3, 1, 3, 2, 1, 4, 3, 0, 1, 2, 1, 1, 1]).natDegree = deg [4, 0, 4, 0, 4, 4, 0, 2, 2, 4, 2, 3, 3, 3, 1, 4, 1, 1, 1, 1, 4, 3, 3, 1, 3, 2, 1, 4, 3, 0, 1, 2, 1, 1, 1] := by
  exact certifiedToList 5 34 Factor130.F [4, 0, 4, 0, 4, 4, 0, 2, 2, 4, 2, 3, 3, 3, 1, 4, 1, 1, 1, 1, 4, 3, 3, 1, 3, 2, 1, 4, 3, 0, 1, 2, 1, 1, 1] (by decide) (by decide) Factor130.certified
theorem product3 : factorsProduct 5 [[4, 1, 1, 1], [4, 2, 0, 1, 2, 3, 3, 0, 1], [4, 2, 3, 2, 3, 3, 2, 4, 3, 1, 0, 4, 2, 4, 3, 3, 2, 3, 3, 4, 2, 2, 2, 3, 3, 0, 0, 1], [4, 0, 4, 0, 4, 4, 0, 2, 2, 4, 2, 3, 3, 3, 1, 4, 1, 1, 1, 1, 4, 3, 3, 1, 3, 2, 1, 4, 3, 0, 1, 2, 1, 1, 1]] = RowsP5.row72 := by
  decide

theorem factor4_1 : (asPoly 11 [9, 7, 9, 1]).Monic ∧
    Irreducible (asPoly 11 [9, 7, 9, 1]) ∧ (asPoly 11 [9, 7, 9, 1]).natDegree = deg [9, 7, 9, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [9, 7, 9, 1] (by decide)
theorem factor4_2 : (asPoly 11 [9, 10, 0, 4, 4, 7, 1, 3, 9, 8, 7, 9, 6, 9, 4, 6, 6, 5, 3, 0, 1, 0, 7, 6, 8, 0, 2, 9, 3, 4, 1, 7, 4, 7, 1]).Monic ∧
    Irreducible (asPoly 11 [9, 10, 0, 4, 4, 7, 1, 3, 9, 8, 7, 9, 6, 9, 4, 6, 6, 5, 3, 0, 1, 0, 7, 6, 8, 0, 2, 9, 3, 4, 1, 7, 4, 7, 1]) ∧ (asPoly 11 [9, 10, 0, 4, 4, 7, 1, 3, 9, 8, 7, 9, 6, 9, 4, 6, 6, 5, 3, 0, 1, 0, 7, 6, 8, 0, 2, 9, 3, 4, 1, 7, 4, 7, 1]).natDegree = deg [9, 10, 0, 4, 4, 7, 1, 3, 9, 8, 7, 9, 6, 9, 4, 6, 6, 5, 3, 0, 1, 0, 7, 6, 8, 0, 2, 9, 3, 4, 1, 7, 4, 7, 1] := by
  exact certifiedToList 11 34 Factor131.F [9, 10, 0, 4, 4, 7, 1, 3, 9, 8, 7, 9, 6, 9, 4, 6, 6, 5, 3, 0, 1, 0, 7, 6, 8, 0, 2, 9, 3, 4, 1, 7, 4, 7, 1] (by decide) (by decide) Factor131.certified
theorem factor4_3 : (asPoly 11 [3, 0, 8, 8, 2, 7, 4, 0, 8, 9, 5, 9, 2, 9, 6, 4, 6, 6, 8, 10, 8, 3, 10, 0, 4, 0, 10, 3, 4, 9, 8, 4, 9, 9, 7, 1]).Monic ∧
    Irreducible (asPoly 11 [3, 0, 8, 8, 2, 7, 4, 0, 8, 9, 5, 9, 2, 9, 6, 4, 6, 6, 8, 10, 8, 3, 10, 0, 4, 0, 10, 3, 4, 9, 8, 4, 9, 9, 7, 1]) ∧ (asPoly 11 [3, 0, 8, 8, 2, 7, 4, 0, 8, 9, 5, 9, 2, 9, 6, 4, 6, 6, 8, 10, 8, 3, 10, 0, 4, 0, 10, 3, 4, 9, 8, 4, 9, 9, 7, 1]).natDegree = deg [3, 0, 8, 8, 2, 7, 4, 0, 8, 9, 5, 9, 2, 9, 6, 4, 6, 6, 8, 10, 8, 3, 10, 0, 4, 0, 10, 3, 4, 9, 8, 4, 9, 9, 7, 1] := by
  exact certifiedToList 11 35 Factor132.F [3, 0, 8, 8, 2, 7, 4, 0, 8, 9, 5, 9, 2, 9, 6, 4, 6, 6, 8, 10, 8, 3, 10, 0, 4, 0, 10, 3, 4, 9, 8, 4, 9, 9, 7, 1] (by decide) (by decide) Factor132.certified
theorem product4 : factorsProduct 11 [[9, 7, 9, 1], [9, 10, 0, 4, 4, 7, 1, 3, 9, 8, 7, 9, 6, 9, 4, 6, 6, 5, 3, 0, 1, 0, 7, 6, 8, 0, 2, 9, 3, 4, 1, 7, 4, 7, 1], [3, 0, 8, 8, 2, 7, 4, 0, 8, 9, 5, 9, 2, 9, 6, 4, 6, 6, 8, 10, 8, 3, 10, 0, 4, 0, 10, 3, 4, 9, 8, 4, 9, 9, 7, 1]] = RowsP11.row72 := by
  decide

theorem order : Irreducible (pascal ℚ 72).charpoly := by
  apply certifyOrderOfFactors 72 (by decide) [(2, [[1, 1, 1], [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1], [1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1], [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1], [1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]]), (3, [[1, 1], [1, 1], [1, 0, 0, 0, 2, 1, 2, 2, 1, 1], [2, 2, 1, 0, 2, 0, 2, 0, 1, 2, 1, 0, 2, 1, 0, 1], [2, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 1, 1, 1, 0, 2, 1, 0, 1, 1, 1], [1, 2, 0, 2, 2, 0, 1, 0, 2, 2, 0, 0, 1, 1, 0, 0, 2, 1, 1, 1, 2, 0, 1, 1, 0, 2, 1]]), (5, [[4, 1, 1, 1], [4, 2, 0, 1, 2, 3, 3, 0, 1], [4, 2, 3, 2, 3, 3, 2, 4, 3, 1, 0, 4, 2, 4, 3, 3, 2, 3, 3, 4, 2, 2, 2, 3, 3, 0, 0, 1], [4, 0, 4, 0, 4, 4, 0, 2, 2, 4, 2, 3, 3, 3, 1, 4, 1, 1, 1, 1, 4, 3, 3, 1, 3, 2, 1, 4, 3, 0, 1, 2, 1, 1, 1]]), (11, [[9, 7, 9, 1], [9, 10, 0, 4, 4, 7, 1, 3, 9, 8, 7, 9, 6, 9, 4, 6, 6, 5, 3, 0, 1, 0, 7, 6, 8, 0, 2, 9, 3, 4, 1, 7, 4, 7, 1], [3, 0, 8, 8, 2, 7, 4, 0, 8, 9, 5, 9, 2, 9, 6, 4, 6, 6, 8, 10, 8, 3, 10, 0, 4, 0, 10, 3, 4, 9, 8, 4, 9, 9, 7, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 72 2 _ _ RowsP2.rowChecked72 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
      · exact factor1_6
    · refine ⟨by norm_num, ?_, certifyReduction 72 3 _ _ RowsP3.rowChecked72 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
    · refine ⟨by norm_num, ?_, certifyReduction 72 5 _ _ RowsP5.rowChecked72 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
    · refine ⟨by norm_num, ?_, certifyReduction 72 11 _ _ RowsP11.rowChecked72 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
  · decide

end ShiftedPascal.Order72
