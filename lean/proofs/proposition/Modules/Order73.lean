import Factors2
import Factors45
import Factors46
import Factors47
import PackedAssembly
import RowsP13
import RowsP2
import RowsP3
import RowsP5
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order73

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 0, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 0, 1]).natDegree = deg [1, 1, 0, 0, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 0, 0, 0, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1]).natDegree = deg [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1] := by
  exact certifiedToList 2 21 Factor4.F [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1] (by decide) (by decide) Factor4.certified
theorem factor1_5 : (asPoly 2 [1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1]).natDegree = deg [1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1] := by
  exact certifiedToList 2 42 Factor133.F [1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1] (by decide) (by decide) Factor133.certified
theorem product1 : factorsProduct 2 [[1, 1], [1, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1], [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1]] = RowsP2.row73 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1]) ∧ (asPoly 3 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1]) ∧ (asPoly 3 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 1] (by decide)
theorem factor2_3 : (asPoly 3 [1, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 2, 1]) ∧ (asPoly 3 [1, 0, 2, 1]).natDegree = deg [1, 0, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 2, 1] (by decide)
theorem factor2_4 : (asPoly 3 [2, 2, 1, 2, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1, 2, 0, 1]) ∧ (asPoly 3 [2, 2, 1, 2, 0, 1]).natDegree = deg [2, 2, 1, 2, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 1, 2, 0, 1] (by decide)
theorem factor2_5 : (asPoly 3 [1, 2, 1, 0, 0, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 1, 0, 0, 1, 0, 1, 1]) ∧ (asPoly 3 [1, 2, 1, 0, 0, 1, 0, 1, 1]).natDegree = deg [1, 2, 1, 0, 0, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 1, 0, 0, 1, 0, 1, 1] (by decide)
theorem factor2_6 : (asPoly 3 [2, 1, 0, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 1, 1, 0, 2, 1, 2, 1, 1, 0, 0, 1, 2, 2, 2, 0, 1, 2, 2, 0, 1, 1, 0, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 0, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 1, 0, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 1, 1, 0, 2, 1, 2, 1, 1, 0, 0, 1, 2, 2, 2, 0, 1, 2, 2, 0, 1, 1, 0, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 0, 0, 2, 1]) ∧ (asPoly 3 [2, 1, 0, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 1, 1, 0, 2, 1, 2, 1, 1, 0, 0, 1, 2, 2, 2, 0, 1, 2, 2, 0, 1, 1, 0, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 0, 0, 2, 1]).natDegree = deg [2, 1, 0, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 1, 1, 0, 2, 1, 2, 1, 1, 0, 0, 1, 2, 2, 2, 0, 1, 2, 2, 0, 1, 1, 0, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 0, 0, 2, 1] := by
  exact certifiedToList 3 55 Factor134.F [2, 1, 0, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 1, 1, 0, 2, 1, 2, 1, 1, 0, 0, 1, 2, 2, 2, 0, 1, 2, 2, 0, 1, 1, 0, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 0, 0, 2, 1] (by decide) (by decide) Factor134.certified
theorem product2 : factorsProduct 3 [[1, 1], [2, 1], [1, 0, 2, 1], [2, 2, 1, 2, 0, 1], [1, 2, 1, 0, 0, 1, 0, 1, 1], [2, 1, 0, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 1, 1, 0, 2, 1, 2, 1, 1, 0, 0, 1, 2, 2, 2, 0, 1, 2, 2, 0, 1, 1, 0, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 0, 0, 2, 1]] = RowsP3.row73 := by
  decide

theorem factor3_1 : (asPoly 5 [3, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 1]) ∧ (asPoly 5 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 1] (by decide)
theorem factor3_2 : (asPoly 5 [2, 2, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 2, 2, 1, 1]) ∧ (asPoly 5 [2, 2, 2, 1, 1]).natDegree = deg [2, 2, 2, 1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 2, 2, 1, 1] (by decide)
theorem factor3_3 : (asPoly 5 [4, 1, 2, 3, 0, 4, 3, 4, 1, 4, 2, 2, 0, 4, 2, 4, 3, 0, 2, 1, 2, 2, 1, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 1, 2, 3, 0, 4, 3, 4, 1, 4, 2, 2, 0, 4, 2, 4, 3, 0, 2, 1, 2, 2, 1, 2, 1]) ∧ (asPoly 5 [4, 1, 2, 3, 0, 4, 3, 4, 1, 4, 2, 2, 0, 4, 2, 4, 3, 0, 2, 1, 2, 2, 1, 2, 1]).natDegree = deg [4, 1, 2, 3, 0, 4, 3, 4, 1, 4, 2, 2, 0, 4, 2, 4, 3, 0, 2, 1, 2, 2, 1, 2, 1] := by
  exact certifiedToList 5 24 Factor135.F [4, 1, 2, 3, 0, 4, 3, 4, 1, 4, 2, 2, 0, 4, 2, 4, 3, 0, 2, 1, 2, 2, 1, 2, 1] (by decide) (by decide) Factor135.certified
theorem factor3_4 : (asPoly 5 [1, 2, 3, 0, 1, 4, 3, 4, 2, 0, 2, 0, 1, 0, 1, 1, 4, 0, 2, 2, 3, 3, 4, 2, 4, 2, 1, 4, 1, 0, 0, 1, 2, 0, 4, 1, 4, 1, 2, 2, 0, 3, 0, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 2, 3, 0, 1, 4, 3, 4, 2, 0, 2, 0, 1, 0, 1, 1, 4, 0, 2, 2, 3, 3, 4, 2, 4, 2, 1, 4, 1, 0, 0, 1, 2, 0, 4, 1, 4, 1, 2, 2, 0, 3, 0, 3, 1]) ∧ (asPoly 5 [1, 2, 3, 0, 1, 4, 3, 4, 2, 0, 2, 0, 1, 0, 1, 1, 4, 0, 2, 2, 3, 3, 4, 2, 4, 2, 1, 4, 1, 0, 0, 1, 2, 0, 4, 1, 4, 1, 2, 2, 0, 3, 0, 3, 1]).natDegree = deg [1, 2, 3, 0, 1, 4, 3, 4, 2, 0, 2, 0, 1, 0, 1, 1, 4, 0, 2, 2, 3, 3, 4, 2, 4, 2, 1, 4, 1, 0, 0, 1, 2, 0, 4, 1, 4, 1, 2, 2, 0, 3, 0, 3, 1] := by
  exact certifiedToList 5 44 Factor136.F [1, 2, 3, 0, 1, 4, 3, 4, 2, 0, 2, 0, 1, 0, 1, 1, 4, 0, 2, 2, 3, 3, 4, 2, 4, 2, 1, 4, 1, 0, 0, 1, 2, 0, 4, 1, 4, 1, 2, 2, 0, 3, 0, 3, 1] (by decide) (by decide) Factor136.certified
theorem product3 : factorsProduct 5 [[3, 1], [2, 2, 2, 1, 1], [4, 1, 2, 3, 0, 4, 3, 4, 1, 4, 2, 2, 0, 4, 2, 4, 3, 0, 2, 1, 2, 2, 1, 2, 1], [1, 2, 3, 0, 1, 4, 3, 4, 2, 0, 2, 0, 1, 0, 1, 1, 4, 0, 2, 2, 3, 3, 4, 2, 4, 2, 1, 4, 1, 0, 0, 1, 2, 0, 4, 1, 4, 1, 2, 2, 0, 3, 0, 3, 1]] = RowsP5.row73 := by
  decide

theorem factor4_1 : (asPoly 7 [2, 1]).Monic ∧
    Irreducible (asPoly 7 [2, 1]) ∧ (asPoly 7 [2, 1]).natDegree = deg [2, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [2, 1] (by decide)
theorem factor4_2 : (asPoly 7 [6, 3, 0, 3, 4, 1, 2, 0, 4, 3, 0, 3, 2, 5, 6, 1]).Monic ∧
    Irreducible (asPoly 7 [6, 3, 0, 3, 4, 1, 2, 0, 4, 3, 0, 3, 2, 5, 6, 1]) ∧ (asPoly 7 [6, 3, 0, 3, 4, 1, 2, 0, 4, 3, 0, 3, 2, 5, 6, 1]).natDegree = deg [6, 3, 0, 3, 4, 1, 2, 0, 4, 3, 0, 3, 2, 5, 6, 1] := by
  exact certifiedToList 7 15 Factor137.F [6, 3, 0, 3, 4, 1, 2, 0, 4, 3, 0, 3, 2, 5, 6, 1] (by decide) (by decide) Factor137.certified
theorem factor4_3 : (asPoly 7 [4, 4, 5, 4, 3, 2, 4, 6, 1, 3, 1, 4, 4, 2, 1, 5, 5, 2, 0, 5, 5, 1]).Monic ∧
    Irreducible (asPoly 7 [4, 4, 5, 4, 3, 2, 4, 6, 1, 3, 1, 4, 4, 2, 1, 5, 5, 2, 0, 5, 5, 1]) ∧ (asPoly 7 [4, 4, 5, 4, 3, 2, 4, 6, 1, 3, 1, 4, 4, 2, 1, 5, 5, 2, 0, 5, 5, 1]).natDegree = deg [4, 4, 5, 4, 3, 2, 4, 6, 1, 3, 1, 4, 4, 2, 1, 5, 5, 2, 0, 5, 5, 1] := by
  exact certifiedToList 7 21 Factor138.F [4, 4, 5, 4, 3, 2, 4, 6, 1, 3, 1, 4, 4, 2, 1, 5, 5, 2, 0, 5, 5, 1] (by decide) (by decide) Factor138.certified
theorem factor4_4 : (asPoly 7 [1, 4, 0, 1, 6, 1, 3, 4, 5, 1, 0, 2, 5, 5, 1, 1, 4, 0, 0, 1, 6, 1, 4, 1, 6, 4, 0, 2, 1, 1, 0, 1, 2, 0, 3, 2, 1]).Monic ∧
    Irreducible (asPoly 7 [1, 4, 0, 1, 6, 1, 3, 4, 5, 1, 0, 2, 5, 5, 1, 1, 4, 0, 0, 1, 6, 1, 4, 1, 6, 4, 0, 2, 1, 1, 0, 1, 2, 0, 3, 2, 1]) ∧ (asPoly 7 [1, 4, 0, 1, 6, 1, 3, 4, 5, 1, 0, 2, 5, 5, 1, 1, 4, 0, 0, 1, 6, 1, 4, 1, 6, 4, 0, 2, 1, 1, 0, 1, 2, 0, 3, 2, 1]).natDegree = deg [1, 4, 0, 1, 6, 1, 3, 4, 5, 1, 0, 2, 5, 5, 1, 1, 4, 0, 0, 1, 6, 1, 4, 1, 6, 4, 0, 2, 1, 1, 0, 1, 2, 0, 3, 2, 1] := by
  exact certifiedToList 7 36 Factor139.F [1, 4, 0, 1, 6, 1, 3, 4, 5, 1, 0, 2, 5, 5, 1, 1, 4, 0, 0, 1, 6, 1, 4, 1, 6, 4, 0, 2, 1, 1, 0, 1, 2, 0, 3, 2, 1] (by decide) (by decide) Factor139.certified
theorem product4 : factorsProduct 7 [[2, 1], [6, 3, 0, 3, 4, 1, 2, 0, 4, 3, 0, 3, 2, 5, 6, 1], [4, 4, 5, 4, 3, 2, 4, 6, 1, 3, 1, 4, 4, 2, 1, 5, 5, 2, 0, 5, 5, 1], [1, 4, 0, 1, 6, 1, 3, 4, 5, 1, 0, 2, 5, 5, 1, 1, 4, 0, 0, 1, 6, 1, 4, 1, 6, 4, 0, 2, 1, 1, 0, 1, 2, 0, 3, 2, 1]] = RowsP7.row73 := by
  decide

theorem factor5_1 : (asPoly 13 [10, 5, 11, 1]).Monic ∧
    Irreducible (asPoly 13 [10, 5, 11, 1]) ∧ (asPoly 13 [10, 5, 11, 1]).natDegree = deg [10, 5, 11, 1] := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact checkFactor_sound 13 [10, 5, 11, 1] (by decide)
theorem factor5_2 : (asPoly 13 [6, 0, 0, 1, 11, 1]).Monic ∧
    Irreducible (asPoly 13 [6, 0, 0, 1, 11, 1]) ∧ (asPoly 13 [6, 0, 0, 1, 11, 1]).natDegree = deg [6, 0, 0, 1, 11, 1] := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact checkFactor_sound 13 [6, 0, 0, 1, 11, 1] (by decide)
theorem factor5_3 : (asPoly 13 [8, 1, 5, 9, 3, 1, 10, 0, 6, 0, 7, 4, 9, 6, 2, 12, 8, 9, 3, 9, 1, 3, 10, 8, 4, 10, 11, 1, 5, 5, 11, 6, 5, 7, 9, 7, 10, 7, 5, 9, 11, 5, 11, 7, 9, 4, 12, 0, 9, 3, 2, 5, 8, 4, 4, 4, 4, 9, 8, 1, 4, 5, 12, 12, 7, 1]).Monic ∧
    Irreducible (asPoly 13 [8, 1, 5, 9, 3, 1, 10, 0, 6, 0, 7, 4, 9, 6, 2, 12, 8, 9, 3, 9, 1, 3, 10, 8, 4, 10, 11, 1, 5, 5, 11, 6, 5, 7, 9, 7, 10, 7, 5, 9, 11, 5, 11, 7, 9, 4, 12, 0, 9, 3, 2, 5, 8, 4, 4, 4, 4, 9, 8, 1, 4, 5, 12, 12, 7, 1]) ∧ (asPoly 13 [8, 1, 5, 9, 3, 1, 10, 0, 6, 0, 7, 4, 9, 6, 2, 12, 8, 9, 3, 9, 1, 3, 10, 8, 4, 10, 11, 1, 5, 5, 11, 6, 5, 7, 9, 7, 10, 7, 5, 9, 11, 5, 11, 7, 9, 4, 12, 0, 9, 3, 2, 5, 8, 4, 4, 4, 4, 9, 8, 1, 4, 5, 12, 12, 7, 1]).natDegree = deg [8, 1, 5, 9, 3, 1, 10, 0, 6, 0, 7, 4, 9, 6, 2, 12, 8, 9, 3, 9, 1, 3, 10, 8, 4, 10, 11, 1, 5, 5, 11, 6, 5, 7, 9, 7, 10, 7, 5, 9, 11, 5, 11, 7, 9, 4, 12, 0, 9, 3, 2, 5, 8, 4, 4, 4, 4, 9, 8, 1, 4, 5, 12, 12, 7, 1] := by
  exact certifiedToList 13 65 Factor140.F [8, 1, 5, 9, 3, 1, 10, 0, 6, 0, 7, 4, 9, 6, 2, 12, 8, 9, 3, 9, 1, 3, 10, 8, 4, 10, 11, 1, 5, 5, 11, 6, 5, 7, 9, 7, 10, 7, 5, 9, 11, 5, 11, 7, 9, 4, 12, 0, 9, 3, 2, 5, 8, 4, 4, 4, 4, 9, 8, 1, 4, 5, 12, 12, 7, 1] (by decide) (by decide) Factor140.certified
theorem product5 : factorsProduct 13 [[10, 5, 11, 1], [6, 0, 0, 1, 11, 1], [8, 1, 5, 9, 3, 1, 10, 0, 6, 0, 7, 4, 9, 6, 2, 12, 8, 9, 3, 9, 1, 3, 10, 8, 4, 10, 11, 1, 5, 5, 11, 6, 5, 7, 9, 7, 10, 7, 5, 9, 11, 5, 11, 7, 9, 4, 12, 0, 9, 3, 2, 5, 8, 4, 4, 4, 4, 9, 8, 1, 4, 5, 12, 12, 7, 1]] = RowsP13.row73 := by
  decide

theorem order : Irreducible (pascal ℚ 73).charpoly := by
  apply certifyOrderOfFactors 73 (by decide) [(2, [[1, 1], [1, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1], [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1]]), (3, [[1, 1], [2, 1], [1, 0, 2, 1], [2, 2, 1, 2, 0, 1], [1, 2, 1, 0, 0, 1, 0, 1, 1], [2, 1, 0, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 1, 1, 0, 2, 1, 2, 1, 1, 0, 0, 1, 2, 2, 2, 0, 1, 2, 2, 0, 1, 1, 0, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 0, 0, 2, 1]]), (5, [[3, 1], [2, 2, 2, 1, 1], [4, 1, 2, 3, 0, 4, 3, 4, 1, 4, 2, 2, 0, 4, 2, 4, 3, 0, 2, 1, 2, 2, 1, 2, 1], [1, 2, 3, 0, 1, 4, 3, 4, 2, 0, 2, 0, 1, 0, 1, 1, 4, 0, 2, 2, 3, 3, 4, 2, 4, 2, 1, 4, 1, 0, 0, 1, 2, 0, 4, 1, 4, 1, 2, 2, 0, 3, 0, 3, 1]]), (7, [[2, 1], [6, 3, 0, 3, 4, 1, 2, 0, 4, 3, 0, 3, 2, 5, 6, 1], [4, 4, 5, 4, 3, 2, 4, 6, 1, 3, 1, 4, 4, 2, 1, 5, 5, 2, 0, 5, 5, 1], [1, 4, 0, 1, 6, 1, 3, 4, 5, 1, 0, 2, 5, 5, 1, 1, 4, 0, 0, 1, 6, 1, 4, 1, 6, 4, 0, 2, 1, 1, 0, 1, 2, 0, 3, 2, 1]]), (13, [[10, 5, 11, 1], [6, 0, 0, 1, 11, 1], [8, 1, 5, 9, 3, 1, 10, 0, 6, 0, 7, 4, 9, 6, 2, 12, 8, 9, 3, 9, 1, 3, 10, 8, 4, 10, 11, 1, 5, 5, 11, 6, 5, 7, 9, 7, 10, 7, 5, 9, 11, 5, 11, 7, 9, 4, 12, 0, 9, 3, 2, 5, 8, 4, 4, 4, 4, 9, 8, 1, 4, 5, 12, 12, 7, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 73 2 _ _ RowsP2.rowChecked73 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
    · refine ⟨by norm_num, ?_, certifyReduction 73 3 _ _ RowsP3.rowChecked73 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
      · exact factor2_5
      · exact factor2_6
    · refine ⟨by norm_num, ?_, certifyReduction 73 5 _ _ RowsP5.rowChecked73 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
    · refine ⟨by norm_num, ?_, certifyReduction 73 7 _ _ RowsP7.rowChecked73 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
      · exact factor4_4
    · refine ⟨by norm_num, ?_, certifyReduction 73 13 _ _ RowsP13.rowChecked73 product5⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor5_1
      · exact factor5_2
      · exact factor5_3
  · decide

end ShiftedPascal.Order73
