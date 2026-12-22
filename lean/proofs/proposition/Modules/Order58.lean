import Factors28
import Factors29
import PackedAssembly
import RowsP11
import RowsP2
import RowsP3
import RowsP5
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order58

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1]).natDegree = deg [1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 0, 1, 1]).natDegree = deg [1, 1, 1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 0, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1]).natDegree = deg [1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1]).natDegree = deg [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1] (by decide)
theorem factor1_6 : (asPoly 2 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1]).natDegree = deg [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1] (by decide)
theorem factor1_7 : (asPoly 2 [1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1]).natDegree = deg [1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1] (by decide)
theorem product1 : factorsProduct 2 [[1, 1], [1, 0, 1, 1], [1, 1, 1, 0, 0, 1, 1], [1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1], [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1], [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1]] = RowsP2.row58 := by
  decide

theorem factor2_1 : (asPoly 3 [2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1]) ∧ (asPoly 3 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 1]) ∧ (asPoly 3 [1, 0, 1]).natDegree = deg [1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 1] (by decide)
theorem factor2_3 : (asPoly 3 [2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 1]) ∧ (asPoly 3 [2, 1, 1]).natDegree = deg [2, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1, 1] (by decide)
theorem factor2_4 : (asPoly 3 [2, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 2, 1]) ∧ (asPoly 3 [2, 2, 2, 1]).natDegree = deg [2, 2, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 2, 1] (by decide)
theorem factor2_5 : (asPoly 3 [2, 2, 2, 2, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 2, 2, 0, 1, 1, 1]) ∧ (asPoly 3 [2, 2, 2, 2, 0, 1, 1, 1]).natDegree = deg [2, 2, 2, 2, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 2, 2, 0, 1, 1, 1] (by decide)
theorem factor2_6 : (asPoly 3 [1, 1, 0, 0, 1, 0, 2, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 0, 0, 1, 0, 2, 2, 2, 1]) ∧ (asPoly 3 [1, 1, 0, 0, 1, 0, 2, 2, 2, 1]).natDegree = deg [1, 1, 0, 0, 1, 0, 2, 2, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 0, 0, 1, 0, 2, 2, 2, 1] (by decide)
theorem factor2_7 : (asPoly 3 [1, 2, 2, 0, 2, 2, 2, 1, 0, 0, 1, 0, 2, 2, 1, 0, 0, 0, 1, 2, 2, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 2, 0, 2, 2, 2, 1, 0, 0, 1, 0, 2, 2, 1, 0, 0, 0, 1, 2, 2, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 1, 0, 1]) ∧ (asPoly 3 [1, 2, 2, 0, 2, 2, 2, 1, 0, 0, 1, 0, 2, 2, 1, 0, 0, 0, 1, 2, 2, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 1, 0, 1]).natDegree = deg [1, 2, 2, 0, 2, 2, 2, 1, 0, 0, 1, 0, 2, 2, 1, 0, 0, 0, 1, 2, 2, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 1, 0, 1] := by
  exact certifiedToList 3 34 Factor82.F [1, 2, 2, 0, 2, 2, 2, 1, 0, 0, 1, 0, 2, 2, 1, 0, 0, 0, 1, 2, 2, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 1, 0, 1] (by decide) (by decide) Factor82.certified
theorem product2 : factorsProduct 3 [[2, 1], [1, 0, 1], [2, 1, 1], [2, 2, 2, 1], [2, 2, 2, 2, 0, 1, 1, 1], [1, 1, 0, 0, 1, 0, 2, 2, 2, 1], [1, 2, 2, 0, 2, 2, 2, 1, 0, 0, 1, 0, 2, 2, 1, 0, 0, 0, 1, 2, 2, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 1, 0, 1]] = RowsP3.row58 := by
  decide

theorem factor3_1 : (asPoly 5 [2, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 1]) ∧ (asPoly 5 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 1] (by decide)
theorem factor3_2 : (asPoly 5 [3, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 2, 1]) ∧ (asPoly 5 [3, 2, 1]).natDegree = deg [3, 2, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 2, 1] (by decide)
theorem factor3_3 : (asPoly 5 [3, 2, 0, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 2, 0, 3, 1]) ∧ (asPoly 5 [3, 2, 0, 3, 1]).natDegree = deg [3, 2, 0, 3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 2, 0, 3, 1] (by decide)
theorem factor3_4 : (asPoly 5 [3, 0, 1, 1, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 0, 1, 1, 2, 1]) ∧ (asPoly 5 [3, 0, 1, 1, 2, 1]).natDegree = deg [3, 0, 1, 1, 2, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 0, 1, 1, 2, 1] (by decide)
theorem factor3_5 : (asPoly 5 [1, 3, 4, 1, 0, 0, 0, 0, 1, 3, 2, 0, 3, 1, 3, 2, 4, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 3, 4, 1, 0, 0, 0, 0, 1, 3, 2, 0, 3, 1, 3, 2, 4, 2, 1]) ∧ (asPoly 5 [1, 3, 4, 1, 0, 0, 0, 0, 1, 3, 2, 0, 3, 1, 3, 2, 4, 2, 1]).natDegree = deg [1, 3, 4, 1, 0, 0, 0, 0, 1, 3, 2, 0, 3, 1, 3, 2, 4, 2, 1] := by
  exact certifiedToList 5 18 Factor83.F [1, 3, 4, 1, 0, 0, 0, 0, 1, 3, 2, 0, 3, 1, 3, 2, 4, 2, 1] (by decide) (by decide) Factor83.certified
theorem factor3_6 : (asPoly 5 [4, 2, 2, 4, 0, 0, 0, 4, 2, 0, 2, 0, 3, 2, 3, 3, 4, 2, 1, 3, 1, 1, 4, 0, 3, 2, 3, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 2, 2, 4, 0, 0, 0, 4, 2, 0, 2, 0, 3, 2, 3, 3, 4, 2, 1, 3, 1, 1, 4, 0, 3, 2, 3, 3, 1]) ∧ (asPoly 5 [4, 2, 2, 4, 0, 0, 0, 4, 2, 0, 2, 0, 3, 2, 3, 3, 4, 2, 1, 3, 1, 1, 4, 0, 3, 2, 3, 3, 1]).natDegree = deg [4, 2, 2, 4, 0, 0, 0, 4, 2, 0, 2, 0, 3, 2, 3, 3, 4, 2, 1, 3, 1, 1, 4, 0, 3, 2, 3, 3, 1] := by
  exact certifiedToList 5 28 Factor84.F [4, 2, 2, 4, 0, 0, 0, 4, 2, 0, 2, 0, 3, 2, 3, 3, 4, 2, 1, 3, 1, 1, 4, 0, 3, 2, 3, 3, 1] (by decide) (by decide) Factor84.certified
theorem product3 : factorsProduct 5 [[2, 1], [3, 2, 1], [3, 2, 0, 3, 1], [3, 0, 1, 1, 2, 1], [1, 3, 4, 1, 0, 0, 0, 0, 1, 3, 2, 0, 3, 1, 3, 2, 4, 2, 1], [4, 2, 2, 4, 0, 0, 0, 4, 2, 0, 2, 0, 3, 2, 3, 3, 4, 2, 1, 3, 1, 1, 4, 0, 3, 2, 3, 3, 1]] = RowsP5.row58 := by
  decide

theorem factor4_1 : (asPoly 7 [6, 6, 1]).Monic ∧
    Irreducible (asPoly 7 [6, 6, 1]) ∧ (asPoly 7 [6, 6, 1]).natDegree = deg [6, 6, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [6, 6, 1] (by decide)
theorem factor4_2 : (asPoly 7 [1, 5, 3, 2, 3, 5, 1]).Monic ∧
    Irreducible (asPoly 7 [1, 5, 3, 2, 3, 5, 1]) ∧ (asPoly 7 [1, 5, 3, 2, 3, 5, 1]).natDegree = deg [1, 5, 3, 2, 3, 5, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [1, 5, 3, 2, 3, 5, 1] (by decide)
theorem factor4_3 : (asPoly 7 [3, 5, 6, 5, 2, 5, 4, 1]).Monic ∧
    Irreducible (asPoly 7 [3, 5, 6, 5, 2, 5, 4, 1]) ∧ (asPoly 7 [3, 5, 6, 5, 2, 5, 4, 1]).natDegree = deg [3, 5, 6, 5, 2, 5, 4, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [3, 5, 6, 5, 2, 5, 4, 1] (by decide)
theorem factor4_4 : (asPoly 7 [2, 6, 1, 6, 0, 2, 0, 0, 5, 4, 6, 6, 1, 0, 6, 3, 1, 2, 5, 5, 1, 5, 5, 5, 4, 5, 0, 4, 4, 2, 5, 4, 0, 1, 0, 5, 5, 4, 4, 1, 4, 1, 3, 1]).Monic ∧
    Irreducible (asPoly 7 [2, 6, 1, 6, 0, 2, 0, 0, 5, 4, 6, 6, 1, 0, 6, 3, 1, 2, 5, 5, 1, 5, 5, 5, 4, 5, 0, 4, 4, 2, 5, 4, 0, 1, 0, 5, 5, 4, 4, 1, 4, 1, 3, 1]) ∧ (asPoly 7 [2, 6, 1, 6, 0, 2, 0, 0, 5, 4, 6, 6, 1, 0, 6, 3, 1, 2, 5, 5, 1, 5, 5, 5, 4, 5, 0, 4, 4, 2, 5, 4, 0, 1, 0, 5, 5, 4, 4, 1, 4, 1, 3, 1]).natDegree = deg [2, 6, 1, 6, 0, 2, 0, 0, 5, 4, 6, 6, 1, 0, 6, 3, 1, 2, 5, 5, 1, 5, 5, 5, 4, 5, 0, 4, 4, 2, 5, 4, 0, 1, 0, 5, 5, 4, 4, 1, 4, 1, 3, 1] := by
  exact certifiedToList 7 43 Factor85.F [2, 6, 1, 6, 0, 2, 0, 0, 5, 4, 6, 6, 1, 0, 6, 3, 1, 2, 5, 5, 1, 5, 5, 5, 4, 5, 0, 4, 4, 2, 5, 4, 0, 1, 0, 5, 5, 4, 4, 1, 4, 1, 3, 1] (by decide) (by decide) Factor85.certified
theorem product4 : factorsProduct 7 [[6, 6, 1], [1, 5, 3, 2, 3, 5, 1], [3, 5, 6, 5, 2, 5, 4, 1], [2, 6, 1, 6, 0, 2, 0, 0, 5, 4, 6, 6, 1, 0, 6, 3, 1, 2, 5, 5, 1, 5, 5, 5, 4, 5, 0, 4, 4, 2, 5, 4, 0, 1, 0, 5, 5, 4, 4, 1, 4, 1, 3, 1]] = RowsP7.row58 := by
  decide

theorem factor5_1 : (asPoly 11 [2, 1]).Monic ∧
    Irreducible (asPoly 11 [2, 1]) ∧ (asPoly 11 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [2, 1] (by decide)
theorem factor5_2 : (asPoly 11 [5, 0, 10, 9, 3, 3, 7, 2, 5, 3, 1]).Monic ∧
    Irreducible (asPoly 11 [5, 0, 10, 9, 3, 3, 7, 2, 5, 3, 1]) ∧ (asPoly 11 [5, 0, 10, 9, 3, 3, 7, 2, 5, 3, 1]).natDegree = deg [5, 0, 10, 9, 3, 3, 7, 2, 5, 3, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [5, 0, 10, 9, 3, 3, 7, 2, 5, 3, 1] (by decide)
theorem factor5_3 : (asPoly 11 [4, 5, 6, 4, 8, 1, 2, 8, 10, 4, 9, 1]).Monic ∧
    Irreducible (asPoly 11 [4, 5, 6, 4, 8, 1, 2, 8, 10, 4, 9, 1]) ∧ (asPoly 11 [4, 5, 6, 4, 8, 1, 2, 8, 10, 4, 9, 1]).natDegree = deg [4, 5, 6, 4, 8, 1, 2, 8, 10, 4, 9, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [4, 5, 6, 4, 8, 1, 2, 8, 10, 4, 9, 1] (by decide)
theorem factor5_4 : (asPoly 11 [8, 3, 3, 7, 0, 4, 10, 2, 0, 2, 7, 6, 1, 5, 1, 4, 9, 8, 5, 9, 3, 4, 0, 10, 1, 10, 0, 4, 2, 5, 10, 2, 3, 3, 7, 2, 1]).Monic ∧
    Irreducible (asPoly 11 [8, 3, 3, 7, 0, 4, 10, 2, 0, 2, 7, 6, 1, 5, 1, 4, 9, 8, 5, 9, 3, 4, 0, 10, 1, 10, 0, 4, 2, 5, 10, 2, 3, 3, 7, 2, 1]) ∧ (asPoly 11 [8, 3, 3, 7, 0, 4, 10, 2, 0, 2, 7, 6, 1, 5, 1, 4, 9, 8, 5, 9, 3, 4, 0, 10, 1, 10, 0, 4, 2, 5, 10, 2, 3, 3, 7, 2, 1]).natDegree = deg [8, 3, 3, 7, 0, 4, 10, 2, 0, 2, 7, 6, 1, 5, 1, 4, 9, 8, 5, 9, 3, 4, 0, 10, 1, 10, 0, 4, 2, 5, 10, 2, 3, 3, 7, 2, 1] := by
  exact certifiedToList 11 36 Factor86.F [8, 3, 3, 7, 0, 4, 10, 2, 0, 2, 7, 6, 1, 5, 1, 4, 9, 8, 5, 9, 3, 4, 0, 10, 1, 10, 0, 4, 2, 5, 10, 2, 3, 3, 7, 2, 1] (by decide) (by decide) Factor86.certified
theorem product5 : factorsProduct 11 [[2, 1], [5, 0, 10, 9, 3, 3, 7, 2, 5, 3, 1], [4, 5, 6, 4, 8, 1, 2, 8, 10, 4, 9, 1], [8, 3, 3, 7, 0, 4, 10, 2, 0, 2, 7, 6, 1, 5, 1, 4, 9, 8, 5, 9, 3, 4, 0, 10, 1, 10, 0, 4, 2, 5, 10, 2, 3, 3, 7, 2, 1]] = RowsP11.row58 := by
  decide

theorem order : Irreducible (pascal ℚ 58).charpoly := by
  apply certifyOrderOfFactors 58 (by decide) [(2, [[1, 1], [1, 0, 1, 1], [1, 1, 1, 0, 0, 1, 1], [1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1], [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1], [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1]]), (3, [[2, 1], [1, 0, 1], [2, 1, 1], [2, 2, 2, 1], [2, 2, 2, 2, 0, 1, 1, 1], [1, 1, 0, 0, 1, 0, 2, 2, 2, 1], [1, 2, 2, 0, 2, 2, 2, 1, 0, 0, 1, 0, 2, 2, 1, 0, 0, 0, 1, 2, 2, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 1, 0, 1]]), (5, [[2, 1], [3, 2, 1], [3, 2, 0, 3, 1], [3, 0, 1, 1, 2, 1], [1, 3, 4, 1, 0, 0, 0, 0, 1, 3, 2, 0, 3, 1, 3, 2, 4, 2, 1], [4, 2, 2, 4, 0, 0, 0, 4, 2, 0, 2, 0, 3, 2, 3, 3, 4, 2, 1, 3, 1, 1, 4, 0, 3, 2, 3, 3, 1]]), (7, [[6, 6, 1], [1, 5, 3, 2, 3, 5, 1], [3, 5, 6, 5, 2, 5, 4, 1], [2, 6, 1, 6, 0, 2, 0, 0, 5, 4, 6, 6, 1, 0, 6, 3, 1, 2, 5, 5, 1, 5, 5, 5, 4, 5, 0, 4, 4, 2, 5, 4, 0, 1, 0, 5, 5, 4, 4, 1, 4, 1, 3, 1]]), (11, [[2, 1], [5, 0, 10, 9, 3, 3, 7, 2, 5, 3, 1], [4, 5, 6, 4, 8, 1, 2, 8, 10, 4, 9, 1], [8, 3, 3, 7, 0, 4, 10, 2, 0, 2, 7, 6, 1, 5, 1, 4, 9, 8, 5, 9, 3, 4, 0, 10, 1, 10, 0, 4, 2, 5, 10, 2, 3, 3, 7, 2, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 58 2 _ _ RowsP2.rowChecked58 product1⟩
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
    · refine ⟨by norm_num, ?_, certifyReduction 58 3 _ _ RowsP3.rowChecked58 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
      · exact factor2_6
      · exact factor2_7
    · refine ⟨by norm_num, ?_, certifyReduction 58 5 _ _ RowsP5.rowChecked58 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
      · exact factor3_5
      · exact factor3_6
    · refine ⟨by norm_num, ?_, certifyReduction 58 7 _ _ RowsP7.rowChecked58 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
      · exact factor4_4
    · refine ⟨by norm_num, ?_, certifyReduction 58 11 _ _ RowsP11.rowChecked58 product5⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor5_1
      · exact factor5_2
      · exact factor5_3
      · exact factor5_4
  · decide

end ShiftedPascal.Order58
