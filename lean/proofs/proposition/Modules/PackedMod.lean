import PackedTree

open Polynomial

namespace ShiftedPascal.Dense

theorem ofDigits_coeff (B : ℕ) (hB : 0 < B) (a : List ℕ) (ha : ∀ x ∈ a, x < B) (i : ℕ) :
    Nat.ofDigits B a / B^i % B = (a[i]?).getD 0 := by
  induction a generalizing i with
  | nil => simp
  | cons a as ih =>
    have h := ha a List.mem_cons_self
    cases i with
    | zero => simp [Nat.ofDigits_cons,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    | succ i =>
      have he : (a + B * Nat.ofDigits B as) / B = Nat.ofDigits B as := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h, zero_add]
      rw [Nat.ofDigits_cons, pow_succ', ← Nat.div_div_eq_div_mul, he,
        ih (fun a ha' => ha a (List.mem_cons_of_mem _ ha'))]
      rfl

def digitsAgree (p B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, L, R => L % B % p == R % B % p
  | depth+1, L, R =>
    let off := B^(2^depth)
    digitsAgree p B depth (L % off) (R % off) &&
      digitsAgree p B depth (L / off) (R / off)

theorem digitsAgree_sound (p B depth L R : ℕ) (h : digitsAgree p B depth L R = true)
    (i : ℕ) (hi : i < 2^depth) :
    L / B^i % B % p = R / B^i % B % p := by
  induction depth generalizing L R i with
  | zero =>
    have h0 : i = 0 := by simp at hi; omega
    subst i
    simpa [digitsAgree] using h
  | succ n ih =>
    simp only [digitsAgree, Bool.and_eq_true] at h
    by_cases hlow : i < 2^n
    · have he (a : ℕ) : a % B^(2^n) / B^i % B = a / B^i % B := by
        have hp : B^(2^n) = B^i * B^(2^n-i) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ 2^n)]
        rw [hp, Nat.mod_mul_right_div_self]
        exact Nat.mod_mod_of_dvd _ (by
          have hh : B^1 ∣ B^(2^n-i) := Nat.pow_dvd_pow _ (by omega)
          simpa using hh)
      simpa only [he] using ih _ _ h.1 i hlow
    · let j := i - 2^n
      have hli : 2^n+j = i := Nat.add_sub_of_le (by omega)
      have hj : j < 2^n := by
        rw [pow_succ] at hi
        dsimp [j]
        omega
      have he (a : ℕ) : a / B^(2^n) / B^j = a / B^i := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, hli]
      simpa only [he] using ih _ _ h.2 j hj

theorem map_eq_of_packed_mod (p B depth : ℕ) (P Q : ℕ[X]) (hB : 1 < B)
    (hP : P.natDegree < 2^depth) (hQ : Q.natDegree < 2^depth)
    (hbP : P.eval 1 < B) (hbQ : Q.eval 1 < B)
    (he : digitsAgree p B depth (P.eval B) (Q.eval B) = true) :
    P.map (Nat.castRingHom (ZMod p)) = Q.map (Nat.castRingHom (ZMod p)) := by
  obtain ⟨a, ha, hpa, hba⟩ := exists_digit_list P (2^depth) hP
  obtain ⟨b, hb, hqb, hbb⟩ := exists_digit_list Q (2^depth) hQ
  have hP' : P.eval B = Nat.ofDigits B a := by rw [← hpa, eval_toPoly]
  have hQ' : Q.eval B = Nat.ofDigits B b := by rw [← hqb, eval_toPoly]
  ext i
  rw [coeff_map,coeff_map]
  by_cases hi : i < 2^depth
  · have h := digitsAgree_sound p B depth _ _ he i hi
    rw [hP', hQ', ofDigits_coeff B (by omega) a (fun x hx => (hba x hx).trans_lt hbP),
      ofDigits_coeff B (by omega) b (fun x hx => (hbb x hx).trans_lt hbQ)] at h
    rw [← hpa,← hqb,coeff_toPoly id rfl,coeff_toPoly id rfl]
    exact (ZMod.natCast_mod _ _).symm.trans
      ((congrArg (fun x : ℕ => (x : ZMod p)) h).trans (ZMod.natCast_mod _ _))
  · rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega),
      coeff_eq_zero_of_natDegree_lt (p := Q) (by omega)]

def verifyMulMod (p depth : ℕ) (a b f q r : Digits) : Bool :=
  let B := a.pack 1 * b.pack 1 + f.pack 1 * q.pack 1 + r.pack 1 + 2
  (a.width + b.width ≤ 2^depth) &&
  (f.width + q.width ≤ 2^depth) &&
  (r.width ≤ 2^depth) &&
  digitsAgree p B depth (a.pack B * b.pack B) (f.pack B * q.pack B + r.pack B)

theorem verifyMulMod_sound (p depth : ℕ) (a b f q r : Digits)
    (h : verifyMulMod p depth a b f q r = true) :
    asPoly p f.flat ∣ asPoly p a.flat * asPoly p b.flat - asPoly p r.flat := by
  simp only [verifyMulMod, Bool.and_eq_true, decide_eq_true_eq,Digits.width_flat] at h
  obtain ⟨⟨⟨ha,hf⟩,hr⟩,he⟩ := h
  let P := toPoly id a.flat * toPoly id b.flat
  let Q := toPoly id f.flat * toPoly id q.flat + toPoly id r.flat
  let B := P.eval 1 + Q.eval 1 + 2
  have hB : 1 < B := by dsimp [B]; omega
  have hP : P.natDegree < 2^depth := by
    have h := natDegree_mul_le (p := toPoly id a.flat) (q := toPoly id b.flat)
    have h1 := toPoly_length_le id a.flat
    have h2 := toPoly_length_le id b.flat
    simp [P]
    have hp : 0 < 2^depth := pow_pos (by decide) _
    omega
  have hQ : Q.natDegree < 2^depth := by
    have h := natDegree_mul_le (p := toPoly id f.flat) (q := toPoly id q.flat)
    have h1 := toPoly_length_le id f.flat
    have h2 := toPoly_length_le id q.flat
    have h3 := toPoly_length_le id r.flat
    have h' := natDegree_add_le (toPoly id f.flat * toPoly id q.flat) (toPoly id r.flat)
    dsimp [Q]
    have hp : 0 < 2^depth := pow_pos (by decide) _
    omega
  have he' : digitsAgree p B depth (P.eval B) (Q.eval B) = true := by
    simp [P,Q,B,eval_toPoly,Digits.pack_flat, Nat.add_assoc] at he ⊢
    exact he
  have hh := map_eq_of_packed_mod p B depth P Q hB hP hQ
    (by dsimp [B]; omega) (by dsimp [B]; omega) he'
  simp only [P,Q,Polynomial.map_add,Polynomial.map_mul,map_toPoly] at hh
  exact ⟨asPoly p q.flat,sub_eq_iff_eq_add.mpr hh⟩

end ShiftedPascal.Dense
