import Mathlib

open Polynomial

namespace ShiftedPascal.Dense

noncomputable def toPoly {R : Type} [Semiring R] (f : ℕ → R) : List ℕ → R[X]
  | [] => 0
  | a :: a' => C (f a) + X * toPoly f a'

theorem toPoly_append {R : Type} [CommSemiring R] (f : ℕ → R) (a b : List ℕ) :
    toPoly f (a ++ b) = toPoly f a + X^a.length * toPoly f b := by
  induction a with
  | nil => simp [toPoly]
  | cons x l ih => simp only [List.cons_append,toPoly,ih,List.length_cons,pow_succ]; ring

theorem toPoly_replicate_zero {R : Type} [CommSemiring R] (f : ℕ → R) (hf : f 0 = 0)
    (n : ℕ) : toPoly f (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,toPoly,hf,ih]

def add (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => ((a+b)%p) :: add p as bs

theorem toPoly_add (p : ℕ) (a b : List ℕ) :
    toPoly (fun n => n : ℕ → ZMod p) (add p a b) =
      toPoly (fun n => n : ℕ → ZMod p) a + toPoly (fun n => n : ℕ → ZMod p) b := by
  induction a generalizing b with
  | nil => simp [add,toPoly]
  | cons a as ih =>
    cases b with
    | nil => simp [add,toPoly]
    | cons b bs =>
      simp only [add,toPoly,ih,ZMod.natCast_mod,Nat.cast_add,map_add]
      ring

def scale (p a : ℕ) (b : List ℕ) : List ℕ :=
  b.map (fun x => (a*x)%p)

theorem toPoly_scale (p a : ℕ) (b : List ℕ) :
    toPoly (fun n => n : ℕ → ZMod p) (scale p a b) =
      C (a : ZMod p) * toPoly (fun n => n : ℕ → ZMod p) b := by
  induction b with
  | nil => simp [scale,toPoly]
  | cons b bs ih =>
    simp only [scale,List.map_cons,toPoly,ZMod.natCast_mod,Nat.cast_mul,map_mul]
    rw [show List.map (fun x => (a*x)%p) bs = scale p a bs from rfl,ih]
    ring

def mul (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, b => add p (scale p a b) (0 :: mul p as b)

theorem toPoly_mul (p : ℕ) (a b : List ℕ) :
    toPoly (fun n => n : ℕ → ZMod p) (mul p a b) =
      toPoly (fun n => n : ℕ → ZMod p) a * toPoly (fun n => n : ℕ → ZMod p) b := by
  induction a with
  | nil => simp [mul,toPoly]
  | cons a as ih =>
    rw [mul,toPoly_add,toPoly_scale,toPoly,toPoly,ih]
    simp
    ring

theorem toPoly_length_le {R : Type} [CommSemiring R] (f : ℕ → R) (p : List ℕ) :
    (toPoly f p).natDegree ≤ p.length - 1 := by
  induction p with
  | nil => simp [toPoly]
  | cons a p ih =>
    cases p with
    | nil => simp [toPoly]
    | cons b q =>
      rw [toPoly]
      refine (natDegree_add_le_of_le (m := 0) (n := (a :: b :: q).length - 1) ?_ ?_).trans ?_
      · simp
      · have h := natDegree_mul_le (p := (X : R[X])) (q := toPoly f (b :: q))
        have hh : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih ⊢
        omega
      · simp

end ShiftedPascal.Dense

namespace ShiftedPascal.Dense

def trim (a : List ℕ) : List ℕ :=
  (a.reverse.dropWhile (· == 0)).reverse

theorem toPoly_trim {R : Type} [CommSemiring R] (f : ℕ → R) (hf : f 0 = 0)
    (a : List ℕ) : toPoly f (trim a) = toPoly f a := by
  unfold trim
  have he := List.takeWhile_append_dropWhile (p := (· == 0)) (l := a.reverse)
  have hz : ∀ z ∈ a.reverse.takeWhile (· == 0), z = 0 := by
    intro z hz
    exact of_decide_eq_true (by
      simpa using List.mem_takeWhile_imp hz)
  have hn : (a.reverse.takeWhile (· == 0)).reverse =
      List.replicate (a.reverse.takeWhile (· == 0)).length 0 := by
    apply (List.eq_replicate_iff).mpr
    refine ⟨List.length_reverse,?_⟩
    intro z hz'
    exact hz z (List.mem_reverse.mp hz')
  have h := congrArg List.reverse he
  rw [List.reverse_append,List.reverse_reverse,hn] at h
  conv_rhs => rw [← h]
  rw [toPoly_append,toPoly_replicate_zero f hf]
  simp

theorem toPoly_getLast_monic {R : Type} [CommSemiring R] [Nontrivial R]
    (f : ℕ → R) {a : List ℕ} (h : a.getLast? = some 1) (hf : f 1 = 1) :
    (toPoly f a).Monic ∧ (toPoly f a).natDegree = a.length-1 := by
  have he := List.dropLast_append_getLast? (l := a) 1 (by simp [h])
  rw [← he,toPoly_append]
  simp only [toPoly,List.length_append,List.length_singleton,Nat.add_sub_cancel,
    hf,C_1,mul_zero,add_zero,mul_one]
  have deg := toPoly_length_le f a.dropLast
  have hlen : 0 < a.length := by
    cases a with
    | nil => simp at h
    | cons => simp
  by_cases ha : a.dropLast = []
  · simp [ha,toPoly,monic_one]
  · have hp : (toPoly f a.dropLast).natDegree < a.dropLast.length := by
      have hh : 0 < a.dropLast.length := List.length_pos_of_ne_nil ha
      omega
    have hdegree : (toPoly f a.dropLast + X^a.dropLast.length).natDegree = a.dropLast.length := by
      have hlt : (toPoly f a.dropLast).natDegree < (X ^ a.dropLast.length : R[X]).natDegree := by
        simpa using hp
      simpa using natDegree_add_eq_right_of_natDegree_lt hlt
    refine ⟨?_,hdegree⟩
    rw [Monic.def,leadingCoeff,hdegree,coeff_add,coeff_eq_zero_of_natDegree_lt hp,coeff_X_pow_self,zero_add]

end ShiftedPascal.Dense
