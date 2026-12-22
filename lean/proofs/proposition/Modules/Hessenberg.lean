import Mathlib

open Polynomial Matrix

namespace ShiftedPascal

def pascal (R : Type) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => (Nat.choose (i.val+1) j.val : R)

def companionBasis (n : ℕ) (a : ℕ → ℚ[X]) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (a j.val).coeff i.val

theorem pascal_map {R S : Type} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) :
    (pascal R n).map f = pascal S n := by
  ext i j
  simp [pascal]

theorem pascal_charpoly_cast (n : ℕ) :
    (pascal ℤ n).charpoly.map (algebraMap ℤ ℚ) = (pascal ℚ n).charpoly := by
  rw [← Matrix.charpoly_map, pascal_map]

end ShiftedPascal

namespace ShiftedPascal

open Finset

noncomputable def coeffPoly (R : Type) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | n+1 => X * coeffPoly R n - ∑ i : Fin (n+1),
      C (Nat.choose (n+1) i.val : R) * coeffPoly R i.val
termination_by n => n
decreasing_by
  all_goals omega

theorem coeffPoly_succ (R : Type) [CommRing R] (n : ℕ) :
    coeffPoly R (n+1) = X * coeffPoly R n - ∑ i ∈ range (n+1),
      C (Nat.choose (n+1) i : R) * coeffPoly R i := by
  rw [coeffPoly]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => C (Nat.choose (n+1) i : R) * coeffPoly R i) (n+1)

theorem pascal_charmatrix_mulVec {R : Type} [CommRing R] (n : ℕ) :
    (pascal R (n+1)).charmatrix *ᵥ (fun j => coeffPoly R j.val) =
      fun i => if i = Fin.last n then coeffPoly R (n+1) else 0 := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  trans X * coeffPoly R i.val - ∑ j : Fin (n+1),
    C (Nat.choose (i.val+1) j.val : R) * coeffPoly R j.val
  · simp only [Matrix.charmatrix_apply,pascal,sub_mul,sum_sub_distrib]
    congr 1
    simp [Matrix.diagonal_apply]
  · by_cases h : i = Fin.last n
    · subst i
      rw [ite_eq_left rfl,Fin.val_last,coeffPoly_succ]
      rw [Fin.sum_univ_eq_sum_range (fun j => C (Nat.choose (n+1) j : R) * coeffPoly R j)]
    · rw [ite_eq_right h,Fin.sum_univ_eq_sum_range (fun j => C (Nat.choose (i.val+1) j : R) * coeffPoly R j)]
      have hi : i.val+1 < n+1 := by
        have hi' := i.isLt
        by_contra! he
        apply h
        exact Fin.ext (by simp; omega)
      have hs : (∑ j ∈ range (i.val+2),
          C (Nat.choose (i.val+1) j : R) * coeffPoly R j) =
          ∑ j ∈ range (n+1), C (Nat.choose (i.val+1) j : R) * coeffPoly R j := by
        apply sum_subset (range_mono (by omega))
        intro j hj hj'
        have hn : i.val+1 < j := by simp only [mem_range,not_lt] at hj'; omega
        simp [Nat.choose_eq_zero_of_lt hn]
      rw [← hs,sum_range_succ, Nat.choose_self,Nat.cast_one,C_1,one_mul]
      have he := coeffPoly_succ R i.val
      rw [he]
      ring

end ShiftedPascal

namespace ShiftedPascal

theorem pascal_charpoly_coeffPoly (R : Type) [CommRing R] (n : ℕ) :
    (pascal R n).charpoly = coeffPoly R n := by
  cases n with
  | zero => simp [Matrix.charpoly,coeffPoly]
  | succ n =>
    let M := (pascal R (n+1)).charmatrix
    let u : Fin (n+1) → R[X] := fun j => coeffPoly R j.val
    let r : Fin (n+1) := Fin.last n
    let col : Fin (n+1) → R[X] := fun i =>
      if i = r then coeffPoly R (n+1) else 0
    have hMv : M *ᵥ u = col := pascal_charmatrix_mulVec n
    have hdet : (M.updateCol 0 col).det = M.det := by
      rw [← hMv]
      have h := M.det_updateCol_sum 0 u
      have he : M *ᵥ u = fun k => ∑ i, u i • M k i := by
        funext k
        simp [Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]
      rw [he,h]
      simp [u,coeffPoly]
    let N : Matrix (Fin n) (Fin n) R[X] := M.submatrix Fin.castSucc Fin.succ
    have hminor : (M.updateCol 0 col).submatrix r.succAbove Fin.succ = N := by
      ext i j
      simp [N,r,Fin.succAbove_last]
    have hlower : N.IsLowerTriangular := by
      intro i j hij
      have hj : i.val + 1 < j.val+1 := by exact Nat.succ_lt_succ (show i < j from hij)
      have hne : i.castSucc ≠ j.succ := fun he => by
        have eq := congrArg Fin.val he
        simp only [Fin.val_castSucc,Fin.val_succ] at eq
        omega
      simp [N,M,Matrix.charmatrix_apply_ne _ _ _ hne,pascal,Nat.choose_eq_zero_of_lt hj]
    have hdiag (i : Fin n) : N i i = -1 := by
      have hn : i.castSucc ≠ i.succ := by
        intro he
        have eq := congrArg Fin.val he
        simp at eq
      simp [N,M,Matrix.charmatrix_apply_ne _ _ _ hn,pascal]
    have hndet : N.det = (-1 : R[X]) ^ n := by
      rw [Matrix.det_of_isLowerTriangular _ hlower]
      simp [hdiag]
    have hc : (M.updateCol 0 col).det = coeffPoly R (n+1) := by
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single r]
      · simp only [Matrix.updateCol_self,col,hminor,hndet]
        change (-1 : R[X]) ^ n * coeffPoly R (n+1) * (-1 : R[X]) ^ n = _
        calc
          _ = coeffPoly R (n+1) * ((-1 : R[X]) * (-1 : R[X])) ^ n := by rw [mul_pow]; ring
          _ = _ := by simp
      · intro i _ hi
        simp [col,hi]
      · simp
    exact hdet.symm.trans hc

end ShiftedPascal
