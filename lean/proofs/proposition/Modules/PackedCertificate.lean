import PackedMod
import FiniteFieldFactors

open Polynomial

namespace ShiftedPascal.Dense

structure PowerClaim (p : ℕ) (f a : Digits) (i : ℕ) (r : Digits) : Prop where
  holds : asPoly p f.flat ∣ (asPoly p a.flat)^i - asPoly p r.flat

theorem mulStep (p : ℕ) (f a b c q input : Digits) (depth : ℕ) (i j k : ℕ) (hk : i+j = k)
    (ha : PowerClaim p f input i a)
    (hb : PowerClaim p f input j b)
    (hc : verifyMulMod p depth a b f q c = true) :
    PowerClaim p f input k c := by
  subst k
  constructor
  rw [pow_add]
  have he := dvd_add (dvd_mul_of_dvd_left ha.holds ((asPoly p input.flat)^j))
    (dvd_mul_of_dvd_right hb.holds (asPoly p a.flat))
  have hh := dvd_add he (verifyMulMod_sound p depth a b f q c hc)
  convert hh using 1 ; ring

noncomputable def frobPoly (p k : ℕ) : (ZMod p)[X] := X^(p^k)

theorem powerStep (p : ℕ) (f a b : Digits) (k : ℕ)
    (ha : asPoly p f.flat ∣ frobPoly p k - asPoly p a.flat)
    (hb : asPoly p f.flat ∣ (asPoly p a.flat)^p - asPoly p b.flat) :
    asPoly p f.flat ∣ frobPoly p (k+1) - asPoly p b.flat := by
  rw [frobPoly, pow_succ, pow_mul]
  change _ ∣ (frobPoly p k)^p - asPoly p b.flat
  have h := dvd_add (ha.trans (sub_dvd_pow_sub_pow _ _ p)) hb
  convert h using 1 ; ring

structure FrobClaim (p : ℕ) (f : Digits) (k : ℕ) (a : Digits) : Prop where
  holds : asPoly p f.flat ∣ frobPoly p k - asPoly p a.flat

theorem powerStepAt (p : ℕ) (f a b : Digits) (k next : ℕ) (he : k+1 = next)
    (ha : FrobClaim p f k a)
    (hb : PowerClaim p f a p b) :
    FrobClaim p f next b := by
  subst next
  exact ⟨powerStep p f a b k ha.holds hb.holds⟩

theorem squareStep (f a b q : Digits) (depth k next : ℕ) (he : k+1 = next)
    (ha : FrobClaim 2 f k a) (hc : verifyMulMod 2 depth a a f q b = true) :
    FrobClaim 2 f next b := by
  apply powerStepAt 2 f a b k next he ha
  constructor
  rw [pow_two]
  exact verifyMulMod_sound 2 depth a a f q b hc

theorem powOneStep (p : ℕ) (f a : Digits) : PowerClaim p f a 1 a := by
  constructor
  simp

theorem rootStep (p : ℕ) (f : Digits) : FrobClaim p f 0 (.leaf [0,1]) := by
  constructor
  simp [frobPoly,Digits.flat,asPoly,toPoly]

theorem proveXPowerEq (p : ℕ) (d : ℕ) (f r : Digits)
    (hr : FrobClaim p f d r) (he : r.flat = [0,1]) :
    asPoly p f.flat ∣ frobPoly p d - X := by
  have h := hr.holds
  rw [he] at h
  have hx : asPoly p [0,1] = X := by simp [asPoly,toPoly]
  rwa [hx] at h

theorem proveXPower (p : ℕ) [NeZero p] (d : ℕ) (f r : Digits)
    (hr : FrobClaim p f d r)
    (hz : remainder p f.flat (subtract p r.flat [0,1]) = []) :
    asPoly p f.flat ∣ frobPoly p d - X := by
  have h₀ := remainder_congr p f.flat (subtract p r.flat [0,1])
  rw [hz,toPoly_subtract] at h₀
  have hx : asPoly p [0,1] = X := by simp [asPoly,toPoly]
  have h₁ : asPoly p f.flat ∣ asPoly p r.flat - X := by simpa [hx,asPoly,toPoly] using h₀
  have h := dvd_add hr.holds h₁
  convert h using 1 ; ring

theorem coprimeStep (p : ℕ) [NeZero p] (d : ℕ) (f r g b q u v : Digits)
    (hr : FrobClaim p f d r)
    (hg : subtract p r.flat [0,1] = g.flat)
    (hc : verifyMul p b g f q (.leaf [1]) u v = true) :
    IsCoprime (asPoly p f.flat) (frobPoly p d - X) := by
  have h := verifyMul_sound p b g f q (.leaf [1]) u v hc
  have hg' : asPoly p g.flat = asPoly p r.flat - X := by
    rw [← hg,toPoly_subtract]
    simp [asPoly,toPoly]
  have hh : asPoly p f.flat ∣ (frobPoly p d-X) - asPoly p g.flat := by
    rw [hg']
    convert hr.holds using 1 ; ring
  obtain ⟨q',hq'⟩ := h
  have hb : IsCoprime (asPoly p f.flat) (asPoly p g.flat) := by
    refine ⟨-q',asPoly p b.flat,?_⟩
    change asPoly p b.flat * asPoly p g.flat - asPoly p [1] = _ at hq'
    have h₁ : asPoly p [1] = 1 := by simp [asPoly,toPoly]
    rw [h₁] at hq'
    linear_combination hq'
  obtain ⟨c,hc⟩ := hh
  rw [show frobPoly p d - X = asPoly p g.flat + asPoly p f.flat * c by
    exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)]
  exact (hb.symm.add_mul_left_left c).symm

structure FrobCoprime (p : ℕ) (f : Digits) (d : ℕ) : Prop where
  holds : IsCoprime (asPoly p f.flat) (frobPoly p d - X)

theorem certifyPackedFactor (p : ℕ) [Fact p.Prime] (f : Digits) (n : ℕ)
    (hn : f.flat.length - 1 = n)
    (hl : f.flat.getLast? = some 1) (hpos : 0 < n)
    (r : Digits) (hF : FrobClaim p f n r) (hr : r.flat = [0,1])
    (hC : ∀ d, 0 < d → d ≤ n/2 → d ∣ n → FrobCoprime p f d) :
    (asPoly p f.flat).Monic ∧ Irreducible (asPoly p f.flat) ∧
      (asPoly p f.flat).natDegree = n := by
  obtain ⟨hm, hd⟩ := toPoly_getLast_monic (fun n => (n : ZMod p)) hl (by simp)
  change (asPoly p f.flat).Monic at hm
  change (asPoly p f.flat).natDegree = _ at hd
  rw [hn] at hd
  refine ⟨hm, ?_,hd⟩
  apply finite_field_irreducible_of_frobenius hm (hd ▸ hpos)
  · rw [hd]
    exact proveXPowerEq p n f r hF hr
  · intro d hdp hdl hdd
    rw [hd] at hdl hdd
    exact (hC d hdp hdl hdd).holds

end ShiftedPascal.Dense
