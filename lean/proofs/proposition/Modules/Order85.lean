import RepairP23Order85Line115
import RepairP23Order85Line119
import Factors61
import Factors62
import PackedAssembly
import RowsP11
import RowsP2
import RowsP23
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order85

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1]).natDegree = deg [1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 1, 1, 1, 1, 0, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 1, 1, 0, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 1, 1, 1, 0, 0, 0, 1, 1]).natDegree = deg [1, 1, 1, 1, 1, 0, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 1, 1, 0, 0, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]).natDegree = deg [1, 1, 0, 1, 1, 1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 0, 0, 1, 0, 0, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 0, 0, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 0, 0, 1, 0, 1, 1]).natDegree = deg [1, 0, 0, 1, 0, 0, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 0, 0, 1, 0, 1, 1] (by decide)
theorem factor1_6 : (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1]).natDegree = deg [1, 1, 0, 1, 0, 1, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1] (by decide)
theorem factor1_7 : (asPoly 2 [1, 0, 1, 1, 0, 1, 1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1, 0, 1, 1, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1, 0, 1, 1, 0, 1, 1]).natDegree = deg [1, 0, 1, 1, 0, 1, 1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1, 0, 1, 1, 0, 1, 1] (by decide)
theorem factor1_8 : (asPoly 2 [1, 0, 1, 0, 0, 0, 0, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 0, 0, 0, 0, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 0, 0, 0, 0, 1, 1, 1]).natDegree = deg [1, 0, 1, 0, 0, 0, 0, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 0, 0, 0, 0, 1, 1, 1] (by decide)
theorem factor1_9 : (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1, 0, 1, 1, 1, 1]).natDegree = deg [1, 0, 0, 1, 1, 0, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 1, 0, 1, 1, 1, 1] (by decide)
theorem factor1_10 : (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 1, 1, 1, 1, 1]).natDegree = deg [1, 1, 0, 0, 0, 1, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 0, 0, 1, 1, 1, 1, 1] (by decide)
theorem factor1_11 : (asPoly 2 [1, 0, 0, 1, 0, 1, 1, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 0, 1, 1, 1, 1, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 0, 1, 1, 1, 1, 1]).natDegree = deg [1, 0, 0, 1, 0, 1, 1, 1, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 0, 1, 1, 1, 1, 1] (by decide)
theorem product1 : factorsProduct 2 [[1, 1], [1, 0, 1, 1], [1, 1, 1, 1, 1, 0, 0, 0, 1, 1], [1, 1, 0, 1, 1, 1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0, 1, 0, 1, 1], [1, 1, 0, 1, 0, 1, 1, 0, 1, 1], [1, 0, 1, 1, 0, 1, 1, 0, 1, 1], [1, 0, 1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 1, 1], [1, 1, 0, 0, 0, 1, 1, 1, 1, 1], [1, 0, 0, 1, 0, 1, 1, 1, 1, 1]] = RowsP2.row85 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1]) ∧ (asPoly 3 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [1, 1, 1, 0, 0, 0, 0, 2, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1, 1, 0, 0, 0, 0, 2, 1, 1]) ∧ (asPoly 3 [1, 1, 1, 0, 0, 0, 0, 2, 1, 1]).natDegree = deg [1, 1, 1, 0, 0, 0, 0, 2, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1, 1, 0, 0, 0, 0, 2, 1, 1] (by decide)
theorem factor2_3 : (asPoly 3 [1, 2, 2, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 2, 2, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1]) ∧ (asPoly 3 [1, 2, 2, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1]).natDegree = deg [1, 2, 2, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 2, 2, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1] (by decide)
theorem factor2_4 : (asPoly 3 [2, 0, 0, 2, 0, 1, 2, 1, 0, 1, 1, 2, 2, 0, 2, 0, 2, 0, 1, 2, 2, 1, 2, 2, 2, 0, 2, 1, 2, 2, 0, 2, 0, 1, 0, 2, 1, 1, 2, 2, 2, 0, 0, 0, 2, 1, 2, 2, 2, 0, 1, 1, 0, 1, 2, 2, 1, 2, 0, 2, 1, 1, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 0, 0, 2, 0, 1, 2, 1, 0, 1, 1, 2, 2, 0, 2, 0, 2, 0, 1, 2, 2, 1, 2, 2, 2, 0, 2, 1, 2, 2, 0, 2, 0, 1, 0, 2, 1, 1, 2, 2, 2, 0, 0, 0, 2, 1, 2, 2, 2, 0, 1, 1, 0, 1, 2, 2, 1, 2, 0, 2, 1, 1, 1]) ∧ (asPoly 3 [2, 0, 0, 2, 0, 1, 2, 1, 0, 1, 1, 2, 2, 0, 2, 0, 2, 0, 1, 2, 2, 1, 2, 2, 2, 0, 2, 1, 2, 2, 0, 2, 0, 1, 0, 2, 1, 1, 2, 2, 2, 0, 0, 0, 2, 1, 2, 2, 2, 0, 1, 1, 0, 1, 2, 2, 1, 2, 0, 2, 1, 1, 1]).natDegree = deg [2, 0, 0, 2, 0, 1, 2, 1, 0, 1, 1, 2, 2, 0, 2, 0, 2, 0, 1, 2, 2, 1, 2, 2, 2, 0, 2, 1, 2, 2, 0, 2, 0, 1, 0, 2, 1, 1, 2, 2, 2, 0, 0, 0, 2, 1, 2, 2, 2, 0, 1, 1, 0, 1, 2, 2, 1, 2, 0, 2, 1, 1, 1] := by
  exact certifiedToList 3 62 Factor181.F [2, 0, 0, 2, 0, 1, 2, 1, 0, 1, 1, 2, 2, 0, 2, 0, 2, 0, 1, 2, 2, 1, 2, 2, 2, 0, 2, 1, 2, 2, 0, 2, 0, 1, 0, 2, 1, 1, 2, 2, 2, 0, 0, 0, 2, 1, 2, 2, 2, 0, 1, 1, 0, 1, 2, 2, 1, 2, 0, 2, 1, 1, 1] (by decide) (by decide) Factor181.certified
theorem product2 : factorsProduct 3 [[1, 1], [1, 1], [1, 1, 1, 0, 0, 0, 0, 2, 1, 1], [1, 2, 2, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1], [2, 0, 0, 2, 0, 1, 2, 1, 0, 1, 1, 2, 2, 0, 2, 0, 2, 0, 1, 2, 2, 1, 2, 2, 2, 0, 2, 1, 2, 2, 0, 2, 0, 1, 0, 2, 1, 1, 2, 2, 2, 0, 0, 0, 2, 1, 2, 2, 2, 0, 1, 1, 0, 1, 2, 2, 1, 2, 0, 2, 1, 1, 1]] = RowsP3.row85 := by
  decide

theorem factor3_1 : (asPoly 5 [3, 1]).Monic ∧
    Irreducible (asPoly 5 [3, 1]) ∧ (asPoly 5 [3, 1]).natDegree = deg [3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [3, 1] (by decide)
theorem factor3_2 : (asPoly 5 [2, 1, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 1, 1]) ∧ (asPoly 5 [2, 1, 1]).natDegree = deg [2, 1, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [2, 1, 1] (by decide)
theorem factor3_3 : (asPoly 5 [1, 4, 4, 4, 0, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 4, 4, 4, 0, 4, 1]) ∧ (asPoly 5 [1, 4, 4, 4, 0, 4, 1]).natDegree = deg [1, 4, 4, 4, 0, 4, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [1, 4, 4, 4, 0, 4, 1] (by decide)
theorem factor3_4 : (asPoly 5 [4, 0, 2, 0, 2, 3, 3, 1, 4, 4, 4, 0, 2, 0, 3, 1, 1, 0, 0, 3, 0, 4, 1, 2, 2, 3, 4, 1, 0, 3, 2, 4, 3, 1, 2, 3, 2, 1, 4, 1, 1, 3, 2, 4, 3, 3, 0, 2, 0, 4, 3, 0, 2, 0, 1, 4, 3, 1, 0, 1, 0, 2, 1, 2, 0, 2, 3, 4, 0, 4, 4, 1, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 0, 2, 0, 2, 3, 3, 1, 4, 4, 4, 0, 2, 0, 3, 1, 1, 0, 0, 3, 0, 4, 1, 2, 2, 3, 4, 1, 0, 3, 2, 4, 3, 1, 2, 3, 2, 1, 4, 1, 1, 3, 2, 4, 3, 3, 0, 2, 0, 4, 3, 0, 2, 0, 1, 4, 3, 1, 0, 1, 0, 2, 1, 2, 0, 2, 3, 4, 0, 4, 4, 1, 3, 1]) ∧ (asPoly 5 [4, 0, 2, 0, 2, 3, 3, 1, 4, 4, 4, 0, 2, 0, 3, 1, 1, 0, 0, 3, 0, 4, 1, 2, 2, 3, 4, 1, 0, 3, 2, 4, 3, 1, 2, 3, 2, 1, 4, 1, 1, 3, 2, 4, 3, 3, 0, 2, 0, 4, 3, 0, 2, 0, 1, 4, 3, 1, 0, 1, 0, 2, 1, 2, 0, 2, 3, 4, 0, 4, 4, 1, 3, 1]).natDegree = deg [4, 0, 2, 0, 2, 3, 3, 1, 4, 4, 4, 0, 2, 0, 3, 1, 1, 0, 0, 3, 0, 4, 1, 2, 2, 3, 4, 1, 0, 3, 2, 4, 3, 1, 2, 3, 2, 1, 4, 1, 1, 3, 2, 4, 3, 3, 0, 2, 0, 4, 3, 0, 2, 0, 1, 4, 3, 1, 0, 1, 0, 2, 1, 2, 0, 2, 3, 4, 0, 4, 4, 1, 3, 1] := by
  exact certifiedToList 5 73 Factor182.F [4, 0, 2, 0, 2, 3, 3, 1, 4, 4, 4, 0, 2, 0, 3, 1, 1, 0, 0, 3, 0, 4, 1, 2, 2, 3, 4, 1, 0, 3, 2, 4, 3, 1, 2, 3, 2, 1, 4, 1, 1, 3, 2, 4, 3, 3, 0, 2, 0, 4, 3, 0, 2, 0, 1, 4, 3, 1, 0, 1, 0, 2, 1, 2, 0, 2, 3, 4, 0, 4, 4, 1, 3, 1] (by decide) (by decide) Factor182.certified
theorem product3 : factorsProduct 5 [[3, 1], [3, 1], [2, 1, 1], [2, 1, 1], [1, 4, 4, 4, 0, 4, 1], [4, 0, 2, 0, 2, 3, 3, 1, 4, 4, 4, 0, 2, 0, 3, 1, 1, 0, 0, 3, 0, 4, 1, 2, 2, 3, 4, 1, 0, 3, 2, 4, 3, 1, 2, 3, 2, 1, 4, 1, 1, 3, 2, 4, 3, 3, 0, 2, 0, 4, 3, 0, 2, 0, 1, 4, 3, 1, 0, 1, 0, 2, 1, 2, 0, 2, 3, 4, 0, 4, 4, 1, 3, 1]] = RowsP5.row85 := by
  decide

theorem factor4_1 : (asPoly 11 [7, 1]).Monic ∧
    Irreducible (asPoly 11 [7, 1]) ∧ (asPoly 11 [7, 1]).natDegree = deg [7, 1] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact checkFactor_sound 11 [7, 1] (by decide)
theorem factor4_2 : (asPoly 11 [1, 8, 8, 0, 2, 0, 1, 2, 10, 9, 4, 7, 5, 10, 2, 7, 5, 2, 5, 9, 3, 1]).Monic ∧
    Irreducible (asPoly 11 [1, 8, 8, 0, 2, 0, 1, 2, 10, 9, 4, 7, 5, 10, 2, 7, 5, 2, 5, 9, 3, 1]) ∧ (asPoly 11 [1, 8, 8, 0, 2, 0, 1, 2, 10, 9, 4, 7, 5, 10, 2, 7, 5, 2, 5, 9, 3, 1]).natDegree = deg [1, 8, 8, 0, 2, 0, 1, 2, 10, 9, 4, 7, 5, 10, 2, 7, 5, 2, 5, 9, 3, 1] := by
  exact certifiedToList 11 21 Factor183.F [1, 8, 8, 0, 2, 0, 1, 2, 10, 9, 4, 7, 5, 10, 2, 7, 5, 2, 5, 9, 3, 1] (by decide) (by decide) Factor183.certified
theorem factor4_3 : (asPoly 11 [6, 0, 2, 6, 4, 4, 0, 2, 1, 1, 2, 1, 9, 2, 2, 9, 2, 5, 2, 4, 9, 7, 4, 1]).Monic ∧
    Irreducible (asPoly 11 [6, 0, 2, 6, 4, 4, 0, 2, 1, 1, 2, 1, 9, 2, 2, 9, 2, 5, 2, 4, 9, 7, 4, 1]) ∧ (asPoly 11 [6, 0, 2, 6, 4, 4, 0, 2, 1, 1, 2, 1, 9, 2, 2, 9, 2, 5, 2, 4, 9, 7, 4, 1]).natDegree = deg [6, 0, 2, 6, 4, 4, 0, 2, 1, 1, 2, 1, 9, 2, 2, 9, 2, 5, 2, 4, 9, 7, 4, 1] := by
  exact certifiedToList 11 23 Factor184.F [6, 0, 2, 6, 4, 4, 0, 2, 1, 1, 2, 1, 9, 2, 2, 9, 2, 5, 2, 4, 9, 7, 4, 1] (by decide) (by decide) Factor184.certified
theorem factor4_4 : (asPoly 11 [6, 4, 9, 5, 6, 7, 5, 10, 9, 10, 1, 4, 4, 1, 9, 8, 5, 9, 10, 8, 3, 10, 4, 10, 5, 8, 4, 9, 9, 1, 3, 3, 2, 0, 1, 3, 0, 3, 7, 5, 1]).Monic ∧
    Irreducible (asPoly 11 [6, 4, 9, 5, 6, 7, 5, 10, 9, 10, 1, 4, 4, 1, 9, 8, 5, 9, 10, 8, 3, 10, 4, 10, 5, 8, 4, 9, 9, 1, 3, 3, 2, 0, 1, 3, 0, 3, 7, 5, 1]) ∧ (asPoly 11 [6, 4, 9, 5, 6, 7, 5, 10, 9, 10, 1, 4, 4, 1, 9, 8, 5, 9, 10, 8, 3, 10, 4, 10, 5, 8, 4, 9, 9, 1, 3, 3, 2, 0, 1, 3, 0, 3, 7, 5, 1]).natDegree = deg [6, 4, 9, 5, 6, 7, 5, 10, 9, 10, 1, 4, 4, 1, 9, 8, 5, 9, 10, 8, 3, 10, 4, 10, 5, 8, 4, 9, 9, 1, 3, 3, 2, 0, 1, 3, 0, 3, 7, 5, 1] := by
  exact certifiedToList 11 40 Factor185.F [6, 4, 9, 5, 6, 7, 5, 10, 9, 10, 1, 4, 4, 1, 9, 8, 5, 9, 10, 8, 3, 10, 4, 10, 5, 8, 4, 9, 9, 1, 3, 3, 2, 0, 1, 3, 0, 3, 7, 5, 1] (by decide) (by decide) Factor185.certified
theorem product4 : factorsProduct 11 [[7, 1], [1, 8, 8, 0, 2, 0, 1, 2, 10, 9, 4, 7, 5, 10, 2, 7, 5, 2, 5, 9, 3, 1], [6, 0, 2, 6, 4, 4, 0, 2, 1, 1, 2, 1, 9, 2, 2, 9, 2, 5, 2, 4, 9, 7, 4, 1], [6, 4, 9, 5, 6, 7, 5, 10, 9, 10, 1, 4, 4, 1, 9, 8, 5, 9, 10, 8, 3, 10, 4, 10, 5, 8, 4, 9, 9, 1, 3, 3, 2, 0, 1, 3, 0, 3, 7, 5, 1]] = RowsP11.row85 := by
  decide

theorem factor5_1 : (asPoly 23 [11, 8, 9, 6, 13, 1, 5, 18, 19, 2, 16, 1]).Monic ∧
    Irreducible (asPoly 23 [11, 8, 9, 6, 13, 1, 5, 18, 19, 2, 16, 1]) ∧ (asPoly 23 [11, 8, 9, 6, 13, 1, 5, 18, 19, 2, 16, 1]).natDegree = deg [11, 8, 9, 6, 13, 1, 5, 18, 19, 2, 16, 1] := by

  exact certifiedToList 23 11 RepairP23Order85Line115.F [11, 8, 9, 6, 13, 1, 5, 18, 19, 2, 16, 1] (by decide) (by decide) RepairP23Order85Line115.certified
theorem factor5_2 : (asPoly 23 [22, 10, 7, 4, 7, 4, 2, 13, 6, 8, 4, 10, 8, 1]).Monic ∧
    Irreducible (asPoly 23 [22, 10, 7, 4, 7, 4, 2, 13, 6, 8, 4, 10, 8, 1]) ∧ (asPoly 23 [22, 10, 7, 4, 7, 4, 2, 13, 6, 8, 4, 10, 8, 1]).natDegree = deg [22, 10, 7, 4, 7, 4, 2, 13, 6, 8, 4, 10, 8, 1] := by

  exact certifiedToList 23 13 RepairP23Order85Line119.F [22, 10, 7, 4, 7, 4, 2, 13, 6, 8, 4, 10, 8, 1] (by decide) (by decide) RepairP23Order85Line119.certified
theorem factor5_3 : (asPoly 23 [21, 21, 10, 16, 19, 21, 11, 21, 18, 2, 18, 6, 6, 22, 14, 14, 10, 10, 21, 14, 1, 6, 21, 10, 6, 6, 4, 18, 21, 18, 3, 16, 2, 2, 1, 12, 22, 17, 8, 3, 0, 15, 7, 0, 13, 6, 5, 1, 6, 11, 3, 22, 20, 16, 11, 12, 11, 1, 4, 20, 1, 1]).Monic ∧
    Irreducible (asPoly 23 [21, 21, 10, 16, 19, 21, 11, 21, 18, 2, 18, 6, 6, 22, 14, 14, 10, 10, 21, 14, 1, 6, 21, 10, 6, 6, 4, 18, 21, 18, 3, 16, 2, 2, 1, 12, 22, 17, 8, 3, 0, 15, 7, 0, 13, 6, 5, 1, 6, 11, 3, 22, 20, 16, 11, 12, 11, 1, 4, 20, 1, 1]) ∧ (asPoly 23 [21, 21, 10, 16, 19, 21, 11, 21, 18, 2, 18, 6, 6, 22, 14, 14, 10, 10, 21, 14, 1, 6, 21, 10, 6, 6, 4, 18, 21, 18, 3, 16, 2, 2, 1, 12, 22, 17, 8, 3, 0, 15, 7, 0, 13, 6, 5, 1, 6, 11, 3, 22, 20, 16, 11, 12, 11, 1, 4, 20, 1, 1]).natDegree = deg [21, 21, 10, 16, 19, 21, 11, 21, 18, 2, 18, 6, 6, 22, 14, 14, 10, 10, 21, 14, 1, 6, 21, 10, 6, 6, 4, 18, 21, 18, 3, 16, 2, 2, 1, 12, 22, 17, 8, 3, 0, 15, 7, 0, 13, 6, 5, 1, 6, 11, 3, 22, 20, 16, 11, 12, 11, 1, 4, 20, 1, 1] := by
  exact certifiedToList 23 61 Factor186.F [21, 21, 10, 16, 19, 21, 11, 21, 18, 2, 18, 6, 6, 22, 14, 14, 10, 10, 21, 14, 1, 6, 21, 10, 6, 6, 4, 18, 21, 18, 3, 16, 2, 2, 1, 12, 22, 17, 8, 3, 0, 15, 7, 0, 13, 6, 5, 1, 6, 11, 3, 22, 20, 16, 11, 12, 11, 1, 4, 20, 1, 1] (by decide) (by decide) Factor186.certified
theorem product5 : factorsProduct 23 [[11, 8, 9, 6, 13, 1, 5, 18, 19, 2, 16, 1], [22, 10, 7, 4, 7, 4, 2, 13, 6, 8, 4, 10, 8, 1], [21, 21, 10, 16, 19, 21, 11, 21, 18, 2, 18, 6, 6, 22, 14, 14, 10, 10, 21, 14, 1, 6, 21, 10, 6, 6, 4, 18, 21, 18, 3, 16, 2, 2, 1, 12, 22, 17, 8, 3, 0, 15, 7, 0, 13, 6, 5, 1, 6, 11, 3, 22, 20, 16, 11, 12, 11, 1, 4, 20, 1, 1]] = RowsP23.row85 := by
  decide

theorem order : Irreducible (pascal ℚ 85).charpoly := by
  apply certifyOrderOfFactors 85 (by decide) [(2, [[1, 1], [1, 0, 1, 1], [1, 1, 1, 1, 1, 0, 0, 0, 1, 1], [1, 1, 0, 1, 1, 1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0, 1, 0, 1, 1], [1, 1, 0, 1, 0, 1, 1, 0, 1, 1], [1, 0, 1, 1, 0, 1, 1, 0, 1, 1], [1, 0, 1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 1, 1], [1, 1, 0, 0, 0, 1, 1, 1, 1, 1], [1, 0, 0, 1, 0, 1, 1, 1, 1, 1]]), (3, [[1, 1], [1, 1], [1, 1, 1, 0, 0, 0, 0, 2, 1, 1], [1, 2, 2, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1], [2, 0, 0, 2, 0, 1, 2, 1, 0, 1, 1, 2, 2, 0, 2, 0, 2, 0, 1, 2, 2, 1, 2, 2, 2, 0, 2, 1, 2, 2, 0, 2, 0, 1, 0, 2, 1, 1, 2, 2, 2, 0, 0, 0, 2, 1, 2, 2, 2, 0, 1, 1, 0, 1, 2, 2, 1, 2, 0, 2, 1, 1, 1]]), (5, [[3, 1], [3, 1], [2, 1, 1], [2, 1, 1], [1, 4, 4, 4, 0, 4, 1], [4, 0, 2, 0, 2, 3, 3, 1, 4, 4, 4, 0, 2, 0, 3, 1, 1, 0, 0, 3, 0, 4, 1, 2, 2, 3, 4, 1, 0, 3, 2, 4, 3, 1, 2, 3, 2, 1, 4, 1, 1, 3, 2, 4, 3, 3, 0, 2, 0, 4, 3, 0, 2, 0, 1, 4, 3, 1, 0, 1, 0, 2, 1, 2, 0, 2, 3, 4, 0, 4, 4, 1, 3, 1]]), (11, [[7, 1], [1, 8, 8, 0, 2, 0, 1, 2, 10, 9, 4, 7, 5, 10, 2, 7, 5, 2, 5, 9, 3, 1], [6, 0, 2, 6, 4, 4, 0, 2, 1, 1, 2, 1, 9, 2, 2, 9, 2, 5, 2, 4, 9, 7, 4, 1], [6, 4, 9, 5, 6, 7, 5, 10, 9, 10, 1, 4, 4, 1, 9, 8, 5, 9, 10, 8, 3, 10, 4, 10, 5, 8, 4, 9, 9, 1, 3, 3, 2, 0, 1, 3, 0, 3, 7, 5, 1]]), (23, [[11, 8, 9, 6, 13, 1, 5, 18, 19, 2, 16, 1], [22, 10, 7, 4, 7, 4, 2, 13, 6, 8, 4, 10, 8, 1], [21, 21, 10, 16, 19, 21, 11, 21, 18, 2, 18, 6, 6, 22, 14, 14, 10, 10, 21, 14, 1, 6, 21, 10, 6, 6, 4, 18, 21, 18, 3, 16, 2, 2, 1, 12, 22, 17, 8, 3, 0, 15, 7, 0, 13, 6, 5, 1, 6, 11, 3, 22, 20, 16, 11, 12, 11, 1, 4, 20, 1, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 85 2 _ _ RowsP2.rowChecked85 product1⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf <;> subst f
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
      · exact factor1_11
    · refine ⟨by norm_num, ?_, certifyReduction 85 3 _ _ RowsP3.rowChecked85 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
      · exact factor2_4
    · refine ⟨by norm_num, ?_, certifyReduction 85 5 _ _ RowsP5.rowChecked85 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_1
      · exact factor3_2
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
    · refine ⟨by norm_num, ?_, certifyReduction 85 11 _ _ RowsP11.rowChecked85 product4⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor4_1
      · exact factor4_2
      · exact factor4_3
      · exact factor4_4
    · refine ⟨by norm_num, ?_, certifyReduction 85 23 _ _ RowsP23.rowChecked85 product5⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor5_1
      · exact factor5_2
      · exact factor5_3
  · decide

end ShiftedPascal.Order85
