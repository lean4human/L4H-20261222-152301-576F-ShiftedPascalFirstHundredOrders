import DifferentialRecurrence
import Recurrence

open Polynomial

namespace ShiftedPascal.Dense

def weighted (p i : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => ((i*a)%p) :: weighted p (i+1) as

theorem toPoly_weighted (p i : ℕ) (a : List ℕ) :
    asPoly p (weighted p i a) =
      C (i : ZMod p) * asPoly p a + X * derivative (asPoly p a) := by
  induction a generalizing i with
  | nil => simp [weighted,asPoly,toPoly]
  | cons a as ih =>
    have h (b : ℕ) (bs : List ℕ) : asPoly p (b :: bs) = C (b : ZMod p) + X * asPoly p bs := rfl
    rw [weighted,h,ih,h,derivative_add,derivative_C,derivative_mul,derivative_X]
    simp only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_add,Nat.cast_one,map_mul,map_add,C_1]
    ring

def diffList (p : ℕ) (a : List ℕ) : List ℕ := subtract p (0 :: a) (weighted p 1 a)

theorem toPoly_diffList (p : ℕ) [NeZero p] (a : List ℕ) :
    asPoly p (diffList p a) = differentialStep (ZMod p) (asPoly p a) := by
  rw [diffList,toPoly_subtract,toPoly_weighted,differentialStep_apply]
  have h : asPoly p (0 :: a) = X * asPoly p a := by simp [asPoly,toPoly]
  rw [h]
  simp
  ring

def iterateDiff (p n : ℕ) (a : List ℕ) : List ℕ := Nat.rec a (fun _ x => diffList p x) n

theorem iterateDiff_toPoly (p : ℕ) [NeZero p] (n : ℕ) (a : List ℕ) :
    asPoly p (iterateDiff p n a) = (differentialStep (ZMod p)^n) (asPoly p a) := by
  induction n with
  | zero => simp [iterateDiff]
  | succ n ih =>
    change asPoly p (diffList p (iterateDiff p n a)) = _
    rw [toPoly_diffList,ih,pow_succ',Module.End.mul_apply]

theorem iterateDiff_coeff (p n : ℕ) [NeZero p] :
    asPoly p (iterateDiff p n [1]) = (pascal (ZMod p) n).charpoly := by
  rw [iterateDiff_toPoly, show (asPoly p [1]) = (1 : (ZMod p)[X]) by simp [asPoly,toPoly],
    ← coeffPoly_differential (ZMod p) n, ← pascal_charpoly_coeffPoly]

theorem iterateDiff_add (p m n : ℕ) (a : List ℕ) :
    iterateDiff p (m + n) a = iterateDiff p n (iterateDiff p m a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change diffList p (iterateDiff p (m+n) a) = diffList p (iterateDiff p n (iterateDiff p m a))
    rw [ih]

theorem iterateDiff_step_at (p i j : ℕ) (a b c : List ℕ) (hij : i+1 = j)
    (hb : iterateDiff p i a = b) (hc : diffList p b = c) :
    iterateDiff p j a = c := by
  subst j
  change diffList p (iterateDiff p i a) = c
  rwa [hb]

end ShiftedPascal.Dense
