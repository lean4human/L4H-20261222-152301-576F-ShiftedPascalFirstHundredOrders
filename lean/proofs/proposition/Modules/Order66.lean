import Factors35
import Factors36
import Factors37
import Factors38
import PackedAssembly
import RowsP11
import RowsP2
import RowsP3
import RowsP5
import RowsP7
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order66

theorem factor1_1 : (asPoly 2 [1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]).natDegree = deg [1, 1, 0, 1, 1, 1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1]).natDegree = deg [1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1] := by
  exact certifiedToList 2 18 Factor105.F [1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1] (by decide) (by decide) Factor105.certified
theorem factor1_4 : (asPoly 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1]).natDegree = deg [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1] := by
  exact certifiedToList 2 18 Factor106.F [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1] (by decide) (by decide) Factor106.certified
theorem factor1_5 : (asPoly 2 [1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1]).natDegree = deg [1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1] := by
  exact certifiedToList 2 18 Factor107.F [1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1] (by decide) (by decide) Factor107.certified
theorem product1 : factorsProduct 2 [[1, 1, 0, 1], [1, 1, 0, 1, 1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1], [1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1]] = RowsP2.row66 := by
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
theorem factor2_4 : (asPoly 3 [2, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 1, 0, 1]) ∧ (asPoly 3 [2, 0, 1, 0, 1]).natDegree = deg [2, 0, 1, 0, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 0, 1, 0, 1] (by decide)
theorem factor2_5 : (asPoly 3 [1, 0, 2, 1, 1, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 0, 2, 1, 1, 2, 1]) ∧ (asPoly 3 [1, 0, 2, 1, 1, 2, 1]).natDegree = deg [1, 0, 2, 1, 1, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 0, 2, 1, 1, 2, 1] (by decide)
theorem factor2_6 : (asPoly 3 [2, 2, 2, 2, 2, 1, 2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 2, 2, 2, 1, 2, 2, 1]) ∧ (asPoly 3 [2, 2, 2, 2, 2, 1, 2, 2, 1]).natDegree = deg [2, 2, 2, 2, 2, 1, 2, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 2, 2, 2, 1, 2, 2, 1] (by decide)
theorem factor2_7 : (asPoly 3 [1, 1, 1, 2, 2, 2, 2, 0, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 1, 2, 1, 2, 1, 1, 0, 1, 1, 2, 1, 0, 0, 0, 2, 2, 1, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 1, 2, 2, 2, 2, 0, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 1, 2, 1, 2, 1, 1, 0, 1, 1, 2, 1, 0, 0, 0, 2, 2, 1, 2, 1]) ∧ (asPoly 3 [1, 1, 1, 2, 2, 2, 2, 0, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 1, 2, 1, 2, 1, 1, 0, 1, 1, 2, 1, 0, 0, 0, 2, 2, 1, 2, 1]).natDegree = deg [1, 1, 1, 2, 2, 2, 2, 0, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 1, 2, 1, 2, 1, 1, 0, 1, 1, 2, 1, 0, 0, 0, 2, 2, 1, 2, 1] := by
  exact certifiedToList 3 43 Factor108.F [1, 1, 1, 2, 2, 2, 2, 0, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 1, 2, 1, 2, 1, 1, 0, 1, 1, 2, 1, 0, 0, 0, 2, 2, 1, 2, 1] (by decide) (by decide) Factor108.certified
theorem product2 : factorsProduct 3 [[2, 1], [1, 0, 1], [2, 1, 1], [2, 0, 1, 0, 1], [1, 0, 2, 1, 1, 2, 1], [2, 2, 2, 2, 2, 1, 2, 2, 1], [1, 1, 1, 2, 2, 2, 2, 0, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 1, 2, 1, 2, 1, 1, 0, 1, 1, 2, 1, 0, 0, 0, 2, 2, 1, 2, 1]] = RowsP3.row66 := by
  decide

theorem factor3_1 : (asPoly 5 [2, 0, 0, 4, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 0, 0, 4, 0, 1, 1, 0, 1]) ∧ (asPoly 5 [2, 0, 0, 4, 0, 1, 1, 0, 1]).natDegree = deg [2, 0, 0, 4, 0, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 0, 0, 4, 0, 1, 1, 0, 1] (by decide)
theorem factor3_2 : (asPoly 5 [1, 2, 1, 3, 4, 4, 4, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 2, 1, 3, 4, 4, 4, 3, 1]) ∧ (asPoly 5 [1, 2, 1, 3, 4, 4, 4, 3, 1]).natDegree = deg [1, 2, 1, 3, 4, 4, 4, 3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 2, 1, 3, 4, 4, 4, 3, 1] (by decide)
theorem factor3_3 : (asPoly 5 [4, 1, 3, 0, 4, 0, 0, 2, 3, 3, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 1, 3, 0, 4, 0, 0, 2, 3, 3, 0, 2, 1]) ∧ (asPoly 5 [4, 1, 3, 0, 4, 0, 0, 2, 3, 3, 0, 2, 1]).natDegree = deg [4, 1, 3, 0, 4, 0, 0, 2, 3, 3, 0, 2, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 1, 3, 0, 4, 0, 0, 2, 3, 3, 0, 2, 1] (by decide)
theorem factor3_4 : (asPoly 5 [4, 0, 4, 1, 0, 0, 2, 4, 4, 0, 4, 4, 4, 3, 3, 0, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 0, 4, 1, 0, 0, 2, 4, 4, 0, 4, 4, 4, 3, 3, 0, 4, 1]) ∧ (asPoly 5 [4, 0, 4, 1, 0, 0, 2, 4, 4, 0, 4, 4, 4, 3, 3, 0, 4, 1]).natDegree = deg [4, 0, 4, 1, 0, 0, 2, 4, 4, 0, 4, 4, 4, 3, 3, 0, 4, 1] := by
  exact certifiedToList 5 17 Factor109.F [4, 0, 4, 1, 0, 0, 2, 4, 4, 0, 4, 4, 4, 3, 3, 0, 4, 1] (by decide) (by decide) Factor109.certified
theorem factor3_5 : (asPoly 5 [3, 3, 4, 1, 4, 1, 3, 4, 1, 0, 0, 0, 0, 3, 1, 0, 1, 4, 1, 4, 0, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 3, 4, 1, 4, 1, 3, 4, 1, 0, 0, 0, 0, 3, 1, 0, 1, 4, 1, 4, 0, 1]) ∧ (asPoly 5 [3, 3, 4, 1, 4, 1, 3, 4, 1, 0, 0, 0, 0, 3, 1, 0, 1, 4, 1, 4, 0, 1]).natDegree = deg [3, 3, 4, 1, 4, 1, 3, 4, 1, 0, 0, 0, 0, 3, 1, 0, 1, 4, 1, 4, 0, 1] := by
  exact certifiedToList 5 21 Factor110.F [3, 3, 4, 1, 4, 1, 3, 4, 1, 0, 0, 0, 0, 3, 1, 0, 1, 4, 1, 4, 0, 1] (by decide) (by decide) Factor110.certified
theorem product3 : factorsProduct 5 [[2, 0, 0, 4, 0, 1, 1, 0, 1], [1, 2, 1, 3, 4, 4, 4, 3, 1], [4, 1, 3, 0, 4, 0, 0, 2, 3, 3, 0, 2, 1], [4, 0, 4, 1, 0, 0, 2, 4, 4, 0, 4, 4, 4, 3, 3, 0, 4, 1], [3, 3, 4, 1, 4, 1, 3, 4, 1, 0, 0, 0, 0, 3, 1, 0, 1, 4, 1, 4, 0, 1]] = RowsP5.row66 := by
  decide

theorem factor4_1 : (asPoly 7 [4, 6, 1]).Monic ∧
    Irreducible (asPoly 7 [4, 6, 1]) ∧ (asPoly 7 [4, 6, 1]).natDegree = deg [4, 6, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [4, 6, 1] (by decide)
theorem factor4_2 : (asPoly 7 [1, 5, 2, 1]).Monic ∧
    Irreducible (asPoly 7 [1, 5, 2, 1]) ∧ (asPoly 7 [1, 5, 2, 1]).natDegree = deg [1, 5, 2, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [1, 5, 2, 1] (by decide)
theorem factor4_3 : (asPoly 7 [5, 1, 2, 3, 1]).Monic ∧
    Irreducible (asPoly 7 [5, 1, 2, 3, 1]) ∧ (asPoly 7 [5, 1, 2, 3, 1]).natDegree = deg [5, 1, 2, 3, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [5, 1, 2, 3, 1] (by decide)
theorem factor4_4 : (asPoly 7 [4, 3, 5, 5, 1, 2, 5, 4, 3, 3, 1, 0, 5, 6, 1]).Monic ∧
    Irreducible (asPoly 7 [4, 3, 5, 5, 1, 2, 5, 4, 3, 3, 1, 0, 5, 6, 1]) ∧ (asPoly 7 [4, 3, 5, 5, 1, 2, 5, 4, 3, 3, 1, 0, 5, 6, 1]).natDegree = deg [4, 3, 5, 5, 1, 2, 5, 4, 3, 3, 1, 0, 5, 6, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact checkFactor_sound 7 [4, 3, 5, 5, 1, 2, 5, 4, 3, 3, 1, 0, 5, 6, 1] (by decide)
theorem factor4_5 : (asPoly 7 [5, 3, 4, 4, 3, 3, 3, 2, 4, 5, 2, 4, 0, 0, 5, 2, 1, 1, 1, 0, 1, 6, 4, 4, 1, 6, 2, 6, 0, 2, 4, 1, 0, 2, 6, 3, 1, 4, 1, 0, 3, 0, 5, 1]).Monic ∧
    Irreducible (asPoly 7 [5, 3, 4, 4, 3, 3, 3, 2, 4, 5, 2, 4, 0, 0, 5, 2, 1, 1, 1, 0, 1, 6, 4, 4, 1, 6, 2, 6, 0, 2, 4, 1, 0, 2, 6, 3, 1, 4, 1, 0, 3, 0, 5, 1]) ∧ (asPoly 7 [5, 3, 4, 4, 3, 3, 3, 2, 4, 5, 2, 4, 0, 0, 5, 2, 1, 1, 1, 0, 1, 6, 4, 4, 1, 6, 2, 6, 0, 2, 4, 1, 0, 2, 6, 3, 1, 4, 1, 0, 3, 0, 5, 1]).natDegree = deg [5, 3, 4, 4, 3, 3, 3, 2, 4, 5, 2, 4, 0, 0, 5, 2, 1, 1, 1, 0, 1, 6, 4, 4, 1, 6, 2, 6, 0, 2, 4, 1, 0, 2, 6, 3, 1, 4, 1, 0, 3, 0, 5, 1] := by
  exact certifiedToList 7 43 Factor111.F [5, 3, 4, 4, 3, 3, 3, 2, 4, 5, 2, 4, 0, 0, 5, 2, 1, 1, 1, 0, 1, 6, 4, 4, 1, 6, 2, 6, 0, 2, 4, 1, 0, 2, 6, 3, 1, 4, 1, 0, 3, 0, 5, 1] (by decide) (by decide) Factor111.certified
theorem product4 : factorsProduct 7 [[4, 6, 1], [1, 5, 2, 1], [5, 1, 2, 3, 1], [4, 3, 5, 5, 1, 2, 5, 4, 3, 3, 1, 0, 5, 6, 1], [5, 3, 4, 4, 3, 3, 3, 2, 4, 5, 2, 4, 0, 0, 5, 2, 1, 1, 1, 0, 1, 6, 4, 4, 1, 6, 2, 6, 0, 2, 4, 1, 0, 2, 6, 3, 1, 4, 1, 0, 3, 0, 5, 1]] = RowsP7.row66 := by
  decide

theorem factor5_1 : (asPoly 11 [6, 1]).Monic ∧
    Irreducible (asPoly 11 [6, 1]) ∧ (asPoly 11 [6, 1]).natDegree = deg [6, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [6, 1] (by decide)
theorem factor5_2 : (asPoly 11 [9, 9, 4, 8, 1, 1, 7, 4, 4, 3, 8, 9, 8, 5, 5, 0, 0, 3, 9, 10, 6, 9, 3, 0, 10, 3, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 11 [9, 9, 4, 8, 1, 1, 7, 4, 4, 3, 8, 9, 8, 5, 5, 0, 0, 3, 9, 10, 6, 9, 3, 0, 10, 3, 0, 1, 1]) ∧ (asPoly 11 [9, 9, 4, 8, 1, 1, 7, 4, 4, 3, 8, 9, 8, 5, 5, 0, 0, 3, 9, 10, 6, 9, 3, 0, 10, 3, 0, 1, 1]).natDegree = deg [9, 9, 4, 8, 1, 1, 7, 4, 4, 3, 8, 9, 8, 5, 5, 0, 0, 3, 9, 10, 6, 9, 3, 0, 10, 3, 0, 1, 1] := by
  exact certifiedToList 11 28 Factor112.F [9, 9, 4, 8, 1, 1, 7, 4, 4, 3, 8, 9, 8, 5, 5, 0, 0, 3, 9, 10, 6, 9, 3, 0, 10, 3, 0, 1, 1] (by decide) (by decide) Factor112.certified
theorem factor5_3 : (asPoly 11 [10, 0, 7, 2, 5, 0, 4, 8, 3, 9, 9, 6, 6, 2, 6, 6, 6, 7, 0, 2, 1, 8, 9, 3, 5, 2, 8, 4, 8, 0, 2, 5, 1, 7, 2, 10, 4, 1]).Monic ∧
    Irreducible (asPoly 11 [10, 0, 7, 2, 5, 0, 4, 8, 3, 9, 9, 6, 6, 2, 6, 6, 6, 7, 0, 2, 1, 8, 9, 3, 5, 2, 8, 4, 8, 0, 2, 5, 1, 7, 2, 10, 4, 1]) ∧ (asPoly 11 [10, 0, 7, 2, 5, 0, 4, 8, 3, 9, 9, 6, 6, 2, 6, 6, 6, 7, 0, 2, 1, 8, 9, 3, 5, 2, 8, 4, 8, 0, 2, 5, 1, 7, 2, 10, 4, 1]).natDegree = deg [10, 0, 7, 2, 5, 0, 4, 8, 3, 9, 9, 6, 6, 2, 6, 6, 6, 7, 0, 2, 1, 8, 9, 3, 5, 2, 8, 4, 8, 0, 2, 5, 1, 7, 2, 10, 4, 1] := by
  exact certifiedToList 11 37 Factor113.F [10, 0, 7, 2, 5, 0, 4, 8, 3, 9, 9, 6, 6, 2, 6, 6, 6, 7, 0, 2, 1, 8, 9, 3, 5, 2, 8, 4, 8, 0, 2, 5, 1, 7, 2, 10, 4, 1] (by decide) (by decide) Factor113.certified
theorem product5 : factorsProduct 11 [[6, 1], [9, 9, 4, 8, 1, 1, 7, 4, 4, 3, 8, 9, 8, 5, 5, 0, 0, 3, 9, 10, 6, 9, 3, 0, 10, 3, 0, 1, 1], [10, 0, 7, 2, 5, 0, 4, 8, 3, 9, 9, 6, 6, 2, 6, 6, 6, 7, 0, 2, 1, 8, 9, 3, 5, 2, 8, 4, 8, 0, 2, 5, 1, 7, 2, 10, 4, 1]] = RowsP11.row66 := by
  decide

theorem order : Irreducible (pascal ℚ 66).charpoly := by
  apply certifyOrderOfFactors 66 (by decide) [(2, [[1, 1, 0, 1], [1, 1, 0, 1, 1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1], [1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1]]), (3, [[2, 1], [1, 0, 1], [2, 1, 1], [2, 0, 1, 0, 1], [1, 0, 2, 1, 1, 2, 1], [2, 2, 2, 2, 2, 1, 2, 2, 1], [1, 1, 1, 2, 2, 2, 2, 0, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 1, 2, 1, 2, 1, 1, 0, 1, 1, 2, 1, 0, 0, 0, 2, 2, 1, 2, 1]]), (5, [[2, 0, 0, 4, 0, 1, 1, 0, 1], [1, 2, 1, 3, 4, 4, 4, 3, 1], [4, 1, 3, 0, 4, 0, 0, 2, 3, 3, 0, 2, 1], [4, 0, 4, 1, 0, 0, 2, 4, 4, 0, 4, 4, 4, 3, 3, 0, 4, 1], [3, 3, 4, 1, 4, 1, 3, 4, 1, 0, 0, 0, 0, 3, 1, 0, 1, 4, 1, 4, 0, 1]]), (7, [[4, 6, 1], [1, 5, 2, 1], [5, 1, 2, 3, 1], [4, 3, 5, 5, 1, 2, 5, 4, 3, 3, 1, 0, 5, 6, 1], [5, 3, 4, 4, 3, 3, 3, 2, 4, 5, 2, 4, 0, 0, 5, 2, 1, 1, 1, 0, 1, 6, 4, 4, 1, 6, 2, 6, 0, 2, 4, 1, 0, 2, 6, 3, 1, 4, 1, 0, 3, 0, 5, 1]]), (11, [[6, 1], [9, 9, 4, 8, 1, 1, 7, 4, 4, 3, 8, 9, 8, 5, 5, 0, 0, 3, 9, 10, 6, 9, 3, 0, 10, 3, 0, 1, 1], [10, 0, 7, 2, 5, 0, 4, 8, 3, 9, 9, 6, 6, 2, 6, 6, 6, 7, 0, 2, 1, 8, 9, 3, 5, 2, 8, 4, 8, 0, 2, 5, 1, 7, 2, 10, 4, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 66 2 _ _ RowsP2.rowChecked66 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor1_1
      · exact factor1_2
      · exact factor1_3
      · exact factor1_4
      · exact factor1_5
    · refine ⟨by norm_num, ?_, certifyReduction 66 3 _ _ RowsP3.rowChecked66 product2⟩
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
    · refine ⟨by norm_num, ?_, certifyReduction 66 5 _ _ RowsP5.rowChecked66 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
      · exact factor3_5
    · refine ⟨by norm_num, ?_, certifyReduction 66 7 _ _ RowsP7.rowChecked66 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
      · exact factor4_4
      · exact factor4_5
    · refine ⟨by norm_num, ?_, certifyReduction 66 11 _ _ RowsP11.rowChecked66 product5⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor5_1
      · exact factor5_2
      · exact factor5_3
  · decide

end ShiftedPascal.Order66
