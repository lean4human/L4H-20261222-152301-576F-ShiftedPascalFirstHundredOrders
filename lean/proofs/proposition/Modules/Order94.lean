import Factors72
import Factors73
import Factors74
import PackedAssembly
import RowsP2
import RowsP3
import RowsP5
open Polynomial ShiftedPascal ShiftedPascal.Dense

namespace ShiftedPascal.Order94

theorem factor1_1 : (asPoly 2 [1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1]) ∧ (asPoly 2 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1] (by decide)
theorem factor1_2 : (asPoly 2 [1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1] (by decide)
theorem factor1_3 : (asPoly 2 [1, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 1]).natDegree = deg [1, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 1] (by decide)
theorem factor1_4 : (asPoly 2 [1, 1, 0, 0, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 0, 0, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 0, 0, 0, 1]).natDegree = deg [1, 1, 0, 0, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 0, 0, 0, 1] (by decide)
theorem factor1_5 : (asPoly 2 [1, 0, 0, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 0, 0, 1]).natDegree = deg [1, 0, 0, 1, 0, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 0, 1, 0, 0, 1] (by decide)
theorem factor1_6 : (asPoly 2 [1, 1, 1, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 1, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 1, 0, 1, 0, 1]).natDegree = deg [1, 1, 1, 0, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 1, 0, 1, 0, 1] (by decide)
theorem factor1_7 : (asPoly 2 [1, 1, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 1, 0, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 1, 0, 1, 1, 0, 1]).natDegree = deg [1, 1, 0, 1, 1, 0, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 1, 0, 1, 1, 0, 1] (by decide)
theorem factor1_8 : (asPoly 2 [1, 0, 1, 0, 1, 0, 0, 0, 1, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 1, 0, 1, 0, 0, 0, 1, 1]) ∧ (asPoly 2 [1, 0, 1, 0, 1, 0, 0, 0, 1, 1]).natDegree = deg [1, 0, 1, 0, 1, 0, 0, 0, 1, 1] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact checkFactor_sound 2 [1, 0, 1, 0, 1, 0, 0, 0, 1, 1] (by decide)
theorem factor1_9 : (asPoly 2 [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1]).natDegree = deg [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1] := by
  exact certifiedToList 2 18 Factor214.F [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1] (by decide) (by decide) Factor214.certified
theorem factor1_10 : (asPoly 2 [1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1]).natDegree = deg [1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1] := by
  exact certifiedToList 2 18 Factor215.F [1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1] (by decide) (by decide) Factor215.certified
theorem factor1_11 : (asPoly 2 [1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1]).Monic ∧
    Irreducible (asPoly 2 [1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1]) ∧ (asPoly 2 [1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1]).natDegree = deg [1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1] := by
  exact certifiedToList 2 18 Factor216.F [1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1] (by decide) (by decide) Factor216.certified
theorem product1 : factorsProduct 2 [[1, 1], [1, 1, 0, 1], [1, 0, 1, 1], [1, 1, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 1], [1, 1, 1, 0, 1, 0, 1], [1, 1, 0, 1, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1], [1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1], [1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1]] = RowsP2.row94 := by
  decide

theorem factor2_1 : (asPoly 3 [1, 1]).Monic ∧
    Irreducible (asPoly 3 [1, 1]) ∧ (asPoly 3 [1, 1]).natDegree = deg [1, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [1, 1] (by decide)
theorem factor2_2 : (asPoly 3 [2, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1]) ∧ (asPoly 3 [2, 2, 1]).natDegree = deg [2, 2, 1] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact checkFactor_sound 3 [2, 2, 1] (by decide)
theorem factor2_3 : (asPoly 3 [2, 2, 1, 1, 2, 0, 1, 0, 0, 1, 1, 1, 2, 0, 0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 0, 2, 0, 1, 2, 2, 0, 2, 2, 0, 1, 0, 2, 0, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 1, 2, 0, 1, 0, 1, 0, 2, 0, 2, 1]).Monic ∧
    Irreducible (asPoly 3 [2, 2, 1, 1, 2, 0, 1, 0, 0, 1, 1, 1, 2, 0, 0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 0, 2, 0, 1, 2, 2, 0, 2, 2, 0, 1, 0, 2, 0, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 1, 2, 0, 1, 0, 1, 0, 2, 0, 2, 1]) ∧ (asPoly 3 [2, 2, 1, 1, 2, 0, 1, 0, 0, 1, 1, 1, 2, 0, 0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 0, 2, 0, 1, 2, 2, 0, 2, 2, 0, 1, 0, 2, 0, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 1, 2, 0, 1, 0, 1, 0, 2, 0, 2, 1]).natDegree = deg [2, 2, 1, 1, 2, 0, 1, 0, 0, 1, 1, 1, 2, 0, 0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 0, 2, 0, 1, 2, 2, 0, 2, 2, 0, 1, 0, 2, 0, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 1, 2, 0, 1, 0, 1, 0, 2, 0, 2, 1] := by
  exact certifiedToList 3 91 Factor217.F [2, 2, 1, 1, 2, 0, 1, 0, 0, 1, 1, 1, 2, 0, 0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 0, 2, 0, 1, 2, 2, 0, 2, 2, 0, 1, 0, 2, 0, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 1, 2, 0, 1, 0, 1, 0, 2, 0, 2, 1] (by decide) (by decide) Factor217.certified
theorem product2 : factorsProduct 3 [[1, 1], [2, 2, 1], [2, 2, 1, 1, 2, 0, 1, 0, 0, 1, 1, 1, 2, 0, 0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 0, 2, 0, 1, 2, 2, 0, 2, 2, 0, 1, 0, 2, 0, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 1, 2, 0, 1, 0, 1, 0, 2, 0, 2, 1]] = RowsP3.row94 := by
  decide

theorem factor3_1 : (asPoly 5 [4, 3, 1]).Monic ∧
    Irreducible (asPoly 5 [4, 3, 1]) ∧ (asPoly 5 [4, 3, 1]).natDegree = deg [4, 3, 1] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact checkFactor_sound 5 [4, 3, 1] (by decide)
theorem factor3_2 : (asPoly 5 [1, 4, 2, 2, 4, 2, 3, 4, 3, 1, 4, 4, 4, 3, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [1, 4, 2, 2, 4, 2, 3, 4, 3, 1, 4, 4, 4, 3, 4, 1]) ∧ (asPoly 5 [1, 4, 2, 2, 4, 2, 3, 4, 3, 1, 4, 4, 4, 3, 4, 1]).natDegree = deg [1, 4, 2, 2, 4, 2, 3, 4, 3, 1, 4, 4, 4, 3, 4, 1] := by
  exact certifiedToList 5 15 Factor218.F [1, 4, 2, 2, 4, 2, 3, 4, 3, 1, 4, 4, 4, 3, 4, 1] (by decide) (by decide) Factor218.certified
theorem factor3_3 : (asPoly 5 [2, 1, 2, 0, 2, 0, 4, 0, 2, 2, 1, 4, 3, 1, 1, 0, 2, 2, 2, 0, 1, 4, 0, 1, 4, 2, 4, 4, 0, 3, 3, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 1, 2, 0, 2, 0, 4, 0, 2, 2, 1, 4, 3, 1, 1, 0, 2, 2, 2, 0, 1, 4, 0, 1, 4, 2, 4, 4, 0, 3, 3, 4, 1]) ∧ (asPoly 5 [2, 1, 2, 0, 2, 0, 4, 0, 2, 2, 1, 4, 3, 1, 1, 0, 2, 2, 2, 0, 1, 4, 0, 1, 4, 2, 4, 4, 0, 3, 3, 4, 1]).natDegree = deg [2, 1, 2, 0, 2, 0, 4, 0, 2, 2, 1, 4, 3, 1, 1, 0, 2, 2, 2, 0, 1, 4, 0, 1, 4, 2, 4, 4, 0, 3, 3, 4, 1] := by
  exact certifiedToList 5 32 Factor219.F [2, 1, 2, 0, 2, 0, 4, 0, 2, 2, 1, 4, 3, 1, 1, 0, 2, 2, 2, 0, 1, 4, 0, 1, 4, 2, 4, 4, 0, 3, 3, 4, 1] (by decide) (by decide) Factor219.certified
theorem factor3_4 : (asPoly 5 [2, 1, 2, 4, 4, 1, 4, 3, 0, 1, 3, 1, 2, 4, 3, 4, 3, 4, 0, 0, 0, 3, 2, 4, 4, 3, 2, 3, 1, 0, 4, 0, 4, 1, 1, 4, 3, 0, 0, 0, 0, 1, 0, 1, 4, 1]).Monic ∧
    Irreducible (asPoly 5 [2, 1, 2, 4, 4, 1, 4, 3, 0, 1, 3, 1, 2, 4, 3, 4, 3, 4, 0, 0, 0, 3, 2, 4, 4, 3, 2, 3, 1, 0, 4, 0, 4, 1, 1, 4, 3, 0, 0, 0, 0, 1, 0, 1, 4, 1]) ∧ (asPoly 5 [2, 1, 2, 4, 4, 1, 4, 3, 0, 1, 3, 1, 2, 4, 3, 4, 3, 4, 0, 0, 0, 3, 2, 4, 4, 3, 2, 3, 1, 0, 4, 0, 4, 1, 1, 4, 3, 0, 0, 0, 0, 1, 0, 1, 4, 1]).natDegree = deg [2, 1, 2, 4, 4, 1, 4, 3, 0, 1, 3, 1, 2, 4, 3, 4, 3, 4, 0, 0, 0, 3, 2, 4, 4, 3, 2, 3, 1, 0, 4, 0, 4, 1, 1, 4, 3, 0, 0, 0, 0, 1, 0, 1, 4, 1] := by
  exact certifiedToList 5 45 Factor220.F [2, 1, 2, 4, 4, 1, 4, 3, 0, 1, 3, 1, 2, 4, 3, 4, 3, 4, 0, 0, 0, 3, 2, 4, 4, 3, 2, 3, 1, 0, 4, 0, 4, 1, 1, 4, 3, 0, 0, 0, 0, 1, 0, 1, 4, 1] (by decide) (by decide) Factor220.certified
theorem product3 : factorsProduct 5 [[4, 3, 1], [1, 4, 2, 2, 4, 2, 3, 4, 3, 1, 4, 4, 4, 3, 4, 1], [2, 1, 2, 0, 2, 0, 4, 0, 2, 2, 1, 4, 3, 1, 1, 0, 2, 2, 2, 0, 1, 4, 0, 1, 4, 2, 4, 4, 0, 3, 3, 4, 1], [2, 1, 2, 4, 4, 1, 4, 3, 0, 1, 3, 1, 2, 4, 3, 4, 3, 4, 0, 0, 0, 3, 2, 4, 4, 3, 2, 3, 1, 0, 4, 0, 4, 1, 1, 4, 3, 0, 0, 0, 0, 1, 0, 1, 4, 1]] = RowsP5.row94 := by
  decide

theorem order : Irreducible (pascal ℚ 94).charpoly := by
  apply certifyOrderOfFactors 94 (by decide) [(2, [[1, 1], [1, 1, 0, 1], [1, 0, 1, 1], [1, 1, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 1], [1, 1, 1, 0, 1, 0, 1], [1, 1, 0, 1, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1], [1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1], [1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1]]), (3, [[1, 1], [2, 2, 1], [2, 2, 1, 1, 2, 0, 1, 0, 0, 1, 1, 1, 2, 0, 0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 0, 2, 0, 1, 2, 2, 0, 2, 2, 0, 1, 0, 2, 0, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 2, 2, 1, 1, 2, 0, 1, 0, 1, 0, 2, 0, 2, 1]]), (5, [[4, 3, 1], [1, 4, 2, 2, 4, 2, 3, 4, 3, 1, 4, 4, 4, 3, 4, 1], [2, 1, 2, 0, 2, 0, 4, 0, 2, 2, 1, 4, 3, 1, 1, 0, 2, 2, 2, 0, 1, 4, 0, 1, 4, 2, 4, 4, 0, 3, 3, 4, 1], [2, 1, 2, 4, 4, 1, 4, 3, 0, 1, 3, 1, 2, 4, 3, 4, 3, 4, 0, 0, 0, 3, 2, 4, 4, 3, 2, 3, 1, 0, 4, 0, 4, 1, 1, 4, 3, 0, 0, 0, 0, 1, 0, 1, 4, 1]])]
  · intro witness hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> subst witness
    · refine ⟨by norm_num, ?_, certifyReduction 94 2 _ _ RowsP2.rowChecked94 product1⟩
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
    · refine ⟨by norm_num, ?_, certifyReduction 94 3 _ _ RowsP3.rowChecked94 product2⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f
      · exact factor2_1
      · exact factor2_2
      · exact factor2_3
    · refine ⟨by norm_num, ?_, certifyReduction 94 5 _ _ RowsP5.rowChecked94 product3⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f
      · exact factor3_1
      · exact factor3_2
      · exact factor3_3
      · exact factor3_4
  · decide

end ShiftedPascal.Order94
