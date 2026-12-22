import Hessenberg

open Polynomial Finset

namespace ShiftedPascal

noncomputable def differentialStep (R : Type) [CommRing R] : R[X] →ₗ[R] R[X] :=
  LinearMap.mulLeft R (X - 1) - (LinearMap.mulLeft R X).comp Polynomial.derivative

theorem differentialStep_apply (R : Type) [CommRing R] (f : R[X]) :
    differentialStep R f = (X - 1) * f - X * derivative f := rfl

theorem differentialStep_add_one (R : Type) [CommRing R] (f : R[X]) :
    (differentialStep R + 1) f = X * f - X * derivative f := by
  change differentialStep R f + f = _
  rw [differentialStep_apply]
  ring

theorem differentialStep_mul_X (R : Type) [CommRing R] (f : R[X]) :
    (differentialStep R + 1) (X * f) = X * differentialStep R f := by
  rw [differentialStep_add_one, differentialStep_apply, derivative_mul, derivative_X]
  ring

theorem differentialStep_pow_mul_X (R : Type) [CommRing R] (n : ℕ) (f : R[X]) :
    ((differentialStep R + 1)^n) (X * f) = X * ((differentialStep R)^n) f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, Module.End.mul_apply]
    rw [differentialStep_mul_X, ih]

theorem differentialStep_binomial (R : Type) [CommRing R] (n : ℕ) :
    X * ((differentialStep R)^n) (1 : R[X]) =
      ∑ i ∈ range (n+2), C (Nat.choose (n+1) i : R) * (differentialStep R ^ i) 1 := by
  have h := (Commute.one_right (differentialStep R)).add_pow (n+1)
  simp only [one_pow, mul_one] at h
  have h' := congrArg (fun g : R[X] →ₗ[R] R[X] => g 1) h
  simp only [LinearMap.sum_apply] at h'
  have hL : ((differentialStep R + 1)^(n+1)) (1 : R[X]) =
      X * ((differentialStep R)^n) 1 := by
    rw [pow_succ,Module.End.mul_apply,differentialStep_add_one]
    simpa using differentialStep_pow_mul_X R n (1 : R[X])
  rw [hL] at h'
  rw [h']
  apply sum_congr rfl
  intro i _
  have he := LinearMap.map_smul (differentialStep R ^ i) (Nat.choose (n+1) i : R) (1 : R[X])
  simpa [Algebra.smul_def, mul_comm] using he

theorem coeffPoly_differential (R : Type) [CommRing R] (n : ℕ) :
    coeffPoly R n = ((differentialStep R)^n) (1 : R[X]) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [coeffPoly]
    | succ n =>
      rw [coeffPoly_succ,ih n (by omega),differentialStep_binomial,sum_range_succ]
      have hs : (∑ i ∈ range (n+1), C (Nat.choose (n+1) i : R) * coeffPoly R i) =
          ∑ i ∈ range (n+1), C (Nat.choose (n+1) i : R) * (differentialStep R ^ i) 1 := by
        apply sum_congr rfl
        intro i hi
        rw [ih i (mem_range.mp hi)]
      rw [hs]
      simp [Nat.choose_self]

theorem coeffPoly_differential_succ (R : Type) [CommRing R] (n : ℕ) :
    coeffPoly R (n+1) = differentialStep R (coeffPoly R n) := by
  rw [coeffPoly_differential,coeffPoly_differential,pow_succ',Module.End.mul_apply]

end ShiftedPascal
