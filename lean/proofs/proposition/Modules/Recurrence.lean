import Hessenberg
import DensePolynomial

open Polynomial Finset

namespace ShiftedPascal.Dense

noncomputable abbrev asPoly (p : ℕ) (a : List ℕ) : (ZMod p)[X] :=
  toPoly (fun n => n : ℕ → ZMod p) a

def binomialMod (p n k : ℕ) : ℕ := (Nat.fast_choose n k) % p

theorem cast_binomialMod (p n k : ℕ) :
    (binomialMod p n k : ZMod p) = (Nat.choose n k : ZMod p) := by
  simp [binomialMod, ZMod.natCast_mod, ← Nat.choose_eq_fast_choose]

def subtract (p : ℕ) (a b : List ℕ) : List ℕ :=
  add p a (scale p (p - 1) b)

theorem toPoly_subtract (p : ℕ) [NeZero p] (a b : List ℕ) :
    asPoly p (subtract p a b) = asPoly p a - asPoly p b := by
  simp only [asPoly, subtract, toPoly_add, toPoly_scale]
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p))]
  simp [sub_eq_add_neg]

def previousSum (p n : ℕ) (coeffs : List (List ℕ)) : List ℕ :=
  (coeffs.zipIdx).foldr
    (fun a acc => add p (scale p (binomialMod p n a.2) a.1) acc) []

theorem toPoly_previousSum (p n : ℕ) (coeffs : List (List ℕ)) (offset : ℕ) :
    asPoly p ((coeffs.zipIdx offset).foldr
      (fun a acc => add p (scale p (binomialMod p n a.2) a.1) acc) []) =
      ∑ i : Fin coeffs.length, C (Nat.choose n (offset + i.val) : ZMod p) *
        asPoly p coeffs[i] := by
  induction coeffs generalizing offset with
  | nil => simp [toPoly]
  | cons a coeffs ih =>
    simp only [List.zipIdx_cons, List.foldr_cons, toPoly_add, toPoly_scale,
      cast_binomialMod, List.length_cons]
    have h := ih (offset+1)
    unfold asPoly at h
    rw [h, Fin.sum_univ_succ]
    simp [Nat.add_comm, Nat.add_left_comm]

def rows (p : ℕ) : ℕ → List (List ℕ)
  | 0 => [[1]]
  | n + 1 =>
    let prior := rows p n
    prior ++ [subtract p (0 :: (prior[n]?).getD []) (previousSum p (n+1) prior)]

theorem rows_length (p n : ℕ) : (rows p n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rows, ih]

theorem toPoly_rows (p : ℕ) [NeZero p] (n i : ℕ) (hi : i < (rows p n).length) :
    asPoly p (((rows p n)[i]?).getD []) = coeffPoly (ZMod p) i := by
  induction n generalizing i with
  | zero =>
    have he : i = 0 := by rw [rows_length] at hi; omega
    subst i
    simp [rows, asPoly, toPoly, coeffPoly]
  | succ n ih =>
    have hr : rows p (n+1) = rows p n ++
        [subtract p (0 :: ((rows p n)[n]?).getD []) (previousSum p (n+1) (rows p n))] := rfl
    by_cases h : i < (rows p n).length
    · rw [hr, List.getElem?_append_left h]
      exact ih i h
    · have he : i = n+1 := by rw [rows_length] at h hi; omega
      subst i
      rw [hr, List.getElem?_append_right (by simp [rows_length]), rows_length, Nat.sub_self]
      change asPoly p (subtract p (0 :: ((rows p n)[n]?).getD []) (previousSum p (n+1) (rows p n))) = _
      have hn : n < (rows p n).length := by rw [rows_length]; omega
      have hshift (a : List ℕ) : asPoly p (0 :: a) = X * asPoly p a := by
        simp [asPoly, toPoly]
      rw [toPoly_subtract, hshift, ih n hn, previousSum, toPoly_previousSum, coeffPoly_succ]
      congr 1
      calc
        _ = ∑ i : Fin (rows p n).length,
            C (Nat.choose (n+1) i.val : ZMod p) * coeffPoly (ZMod p) i.val := by
          apply sum_congr rfl
          intro j _
          have hj' := ih j.val j.isLt
          rw [List.getElem?_eq_getElem j.isLt] at hj'
          simpa using congrArg (fun a => C (Nat.choose (n+1) j.val : ZMod p) * a) hj'
        _ = _ := by
          rw [Fin.sum_univ_eq_sum_range
            (fun j => C (Nat.choose (n+1) j : ZMod p) * coeffPoly (ZMod p) j), rows_length]

def coefficients (p n : ℕ) : List ℕ := ((rows p n)[n]?).getD []

theorem toPoly_coefficients (p : ℕ) [NeZero p] (n : ℕ) :
    asPoly p (coefficients p n) = (pascal (ZMod p) n).charpoly := by
  have hn : n < (rows p n).length := by rw [rows_length]; omega
  exact (toPoly_rows p n n hn).trans (pascal_charpoly_coeffPoly (ZMod p) n).symm

end ShiftedPascal.Dense
