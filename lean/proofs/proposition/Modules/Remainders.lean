import Recurrence

open Polynomial
namespace ShiftedPascal.Dense

def shift (k : ℕ) (a : List ℕ) : List ℕ := List.replicate k 0 ++ a

theorem toPoly_shift (p k : ℕ) (a : List ℕ) :
    asPoly p (shift k a) = X^k * asPoly p a := by
  simp [asPoly, shift, toPoly_append, toPoly_replicate_zero, Nat.cast_zero]

def reduceStep (p : ℕ) (f a : List ℕ) : List ℕ :=
  if a.length < f.length then a else
    trim (subtract p a (shift (a.length-f.length) (scale p (a.getLastD 0) f)))

theorem asPoly_trim (p : ℕ) (a : List ℕ) : asPoly p (trim a) = asPoly p a :=
  toPoly_trim _ (by simp) _

theorem reduceStep_congr (p : ℕ) [NeZero p] (f a : List ℕ) :
    asPoly p f ∣ asPoly p a - asPoly p (reduceStep p f a) := by
  unfold reduceStep
  split
  · simp
  · rw [asPoly_trim, toPoly_subtract, toPoly_shift]
    rw [show asPoly p (scale p (a.getLastD 0) f) = C (a.getLastD 0 : ZMod p) * asPoly p f from toPoly_scale _ _ _]
    ring_nf
    exact dvd_mul_left _ _

def reduceAux (p : ℕ) (f : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, a => a
  | k+1, a =>
    if a.length < f.length then a
    else reduceAux p f k (reduceStep p f a)

def remainder (p : ℕ) (f a : List ℕ) : List ℕ := reduceAux p f a.length (trim a)

theorem reduceAux_congr (p : ℕ) [NeZero p] (f : List ℕ) (k : ℕ) (a : List ℕ) :
    asPoly p f ∣ asPoly p a - asPoly p (reduceAux p f k a) := by
  induction k generalizing a with
  | zero => simp [reduceAux]
  | succ k ih =>
    rw [reduceAux]
    split
    · simp
    · have h := dvd_add (reduceStep_congr p f a) (ih (reduceStep p f a))
      exact (by convert h using 1; ring)

theorem remainder_congr (p : ℕ) [NeZero p] (f a : List ℕ) :
    asPoly p f ∣ asPoly p a - asPoly p (remainder p f a) := by
  have h := reduceAux_congr p f a.length (trim a)
  rw [show asPoly p (trim a) = asPoly p a from toPoly_trim _ (by simp) _] at h
  exact h

def mulMod (p : ℕ) (f a b : List ℕ) : List ℕ :=
  remainder p f (mul p a b)

theorem mulMod_congr (p : ℕ) [NeZero p] (f a b : List ℕ) :
    asPoly p f ∣ asPoly p a * asPoly p b - asPoly p (mulMod p f a b) := by
  exact (by simpa only [mulMod, asPoly, ← toPoly_mul] using remainder_congr p f (mul p a b))

def powerSmall (p : ℕ) (f a : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k+1 => mulMod p f a (powerSmall p f a k)

theorem powerSmall_congr (p : ℕ) [NeZero p] (f a : List ℕ) (k : ℕ) :
    asPoly p f ∣ (asPoly p a)^k - asPoly p (powerSmall p f a k) := by
  induction k with
  | zero => simp [powerSmall, asPoly, toPoly]
  | succ k ih =>
    rw [powerSmall, pow_succ']
    have h := dvd_add (dvd_mul_of_dvd_right ih (asPoly p a))
      (mulMod_congr p f a (powerSmall p f a k))
    exact (by convert h using 1; ring)

def frobenius (p : ℕ) (f : List ℕ) : ℕ → List ℕ
  | 0 => [0,1]
  | k+1 => powerSmall p f (frobenius p f k) p

theorem frobenius_congr (p : ℕ) [NeZero p] (f : List ℕ) (k : ℕ) :
    asPoly p f ∣ (X : (ZMod p)[X])^(p^k) - asPoly p (frobenius p f k) := by
  induction k with
  | zero => simp [frobenius, asPoly, toPoly]
  | succ k ih =>
    rw [frobenius, pow_succ, pow_mul]
    have hpow := ih.trans (sub_dvd_pow_sub_pow ((X : (ZMod p)[X])^(p^k))
      (asPoly p (frobenius p f k)) p)
    have h := dvd_add hpow (powerSmall_congr p f (frobenius p f k) p)
    exact (by convert h using 1; ring)

def leadNormalized (p : ℕ) (b : List ℕ) : List ℕ :=
  scale p ((b.getLastD 0)^(p-2) % p) b

theorem toPoly_leadNormalized_dvd (p : ℕ) (b : List ℕ) :
    asPoly p b ∣ asPoly p (leadNormalized p b) := by
  unfold leadNormalized
  exact (by
    simp only [asPoly, toPoly_scale]
    exact dvd_mul_left _ _)

def coprimeAux (p : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | k+1, a, b =>
    match b with
    | [] => false
    | [c] => c % p != 0
    | _ :: _ :: _ =>
      coprimeAux p k b (remainder p (leadNormalized p b) a)

theorem coprimeAux_sound (p : ℕ) [Fact p.Prime] (k : ℕ) (a b : List ℕ)
    (h : coprimeAux p k a b = true) : IsCoprime (asPoly p a) (asPoly p b) := by
  induction k generalizing a b with
  | zero => simp [coprimeAux] at h
  | succ k ih =>
    cases b with
    | nil => simp [coprimeAux] at h
    | cons c b =>
      cases b with
      | nil =>
        simp [coprimeAux] at h
        have hc : (c : ZMod p) ≠ 0 := by
          intro hc
          apply h
          simpa [ZMod.val_natCast] using congrArg ZMod.val hc
        have hu : IsUnit (asPoly p [c]) := by
          simpa [asPoly, toPoly] using (isUnit_iff_ne_zero.mpr hc).map (C : ZMod p →+* (ZMod p)[X])
        obtain ⟨u, he⟩ := hu
        exact ⟨0, ↑u⁻¹, by rw [← he]; simp⟩
      | cons d b =>
        let f := c :: d :: b
        let r := remainder p (leadNormalized p f) a
        have hcop : IsCoprime (asPoly p r) (asPoly p f) := (ih f r h).symm
        obtain ⟨q, hq⟩ := (toPoly_leadNormalized_dvd p f).trans
          (remainder_congr p (leadNormalized p f) a)
        have ha : asPoly p a = asPoly p r + asPoly p f * q := by
          change asPoly p a - asPoly p r = _ at hq
          exact (sub_eq_iff_eq_add.mp hq).trans (add_comm _ _)
        rw [show c :: d :: b = f from rfl, ha]
        exact hcop.add_mul_left_left q

def coprime (p : ℕ) (a b : List ℕ) : Bool := coprimeAux p (a.length+b.length+1) a (trim b)

theorem coprime_sound (p : ℕ) [Fact p.Prime] (a b : List ℕ)
    (h : coprime p a b = true) : IsCoprime (asPoly p a) (asPoly p b) := by
  simpa only [asPoly_trim] using coprimeAux_sound p _ a (trim b) h

end ShiftedPascal.Dense
