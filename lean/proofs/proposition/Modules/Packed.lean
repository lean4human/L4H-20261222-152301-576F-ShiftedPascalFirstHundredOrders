import Remainders

open Polynomial
namespace ShiftedPascal.Dense

theorem coeff_toPoly {R : Type} [Semiring R] (f : ℕ → R) (h : f 0 = 0)
    (a : List ℕ) (i : ℕ) : (toPoly f a).coeff i = f ((a[i]?).getD 0) := by
  induction a generalizing i with
  | nil => simp [toPoly,h]
  | cons a tail ih =>
    cases i <;> simp [toPoly, coeff_X_mul, ih]

theorem eval_toPoly (B : ℕ) (a : List ℕ) :
    (toPoly id a).eval B = Nat.ofDigits B a := by
  induction a with
  | nil => simp [toPoly]
  | cons a tail ih => simp [toPoly, Nat.ofDigits_cons, ih]

theorem exists_digit_list (P : ℕ[X]) (n : ℕ) (h : P.natDegree < n) :
    ∃ L : List ℕ, L.length = n ∧ toPoly id L = P ∧ ∀ l ∈ L, l ≤ P.eval 1 := by
  let L := (List.range n).map P.coeff
  refine ⟨L, by simp [L], ?_, ?_⟩
  · ext i
    rw [coeff_toPoly id rfl]
    by_cases hi : i < n
    · simp [L,hi]
    · have hp := coeff_eq_zero_of_natDegree_lt (p := P) (by omega : P.natDegree < i)
      have hn : L.length ≤ i := by simpa [L] using hi
      rw [List.getElem?_eq_none hn]
      exact hp.symm
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    have he : P.eval 1 = ∑ i ∈ P.support, P.coeff i := by
      simp [Polynomial.eval_eq_sum,Polynomial.sum]
    rw [he]
    by_cases hs : i ∈ P.support
    · exact Finset.single_le_sum (f := P.coeff) (fun k hk => Nat.zero_le _) hs
    · simp [show P.coeff i = 0 from not_not.mp (fun h => hs (mem_support_iff.mpr h))]

theorem eq_of_packed (P Q : ℕ[X]) (B n : ℕ) (hB : 1 < B)
    (hP : P.natDegree < n) (hQ : Q.natDegree < n)
    (hPbound : P.eval 1 < B) (hQbound : Q.eval 1 < B)
    (he : P.eval B = Q.eval B) : P = Q := by
  obtain ⟨L,hL,heL,hl⟩ := exists_digit_list P n hP
  obtain ⟨M,hM,heM,hm⟩ := exists_digit_list Q n hQ
  rw [← heL, ← heM]
  congr 1
  apply Nat.ofDigits_inj_of_len_eq hB (hL.trans hM.symm)
    (fun l h => (hl l h).trans_lt hPbound) (fun l h => (hm l h).trans_lt hQbound)
  simpa [← eval_toPoly,heL,heM] using he

theorem map_toPoly (p : ℕ) (a : List ℕ) :
    (toPoly id a).map (Nat.castRingHom (ZMod p)) = asPoly p a := by
  induction a with
  | nil => simp [toPoly,asPoly]
  | cons a tail ih => simp [toPoly, asPoly, Polynomial.map_add, Polynomial.map_mul, ih]

def checkMulRemainder (p : ℕ) (a b f q r u v : List ℕ) : Bool :=
  let bnd := Nat.ofDigits 1 a * Nat.ofDigits 1 b + p * Nat.ofDigits 1 u +
    Nat.ofDigits 1 f * Nat.ofDigits 1 q + Nat.ofDigits 1 r + p * Nat.ofDigits 1 v + 2
  (Nat.ofDigits bnd a * Nat.ofDigits bnd b + p * Nat.ofDigits bnd u ==
    Nat.ofDigits bnd f * Nat.ofDigits bnd q + Nat.ofDigits bnd r + p * Nat.ofDigits bnd v)

theorem checkMulRemainder_sound (p : ℕ) (a b f q r u v : List ℕ)
    (h : checkMulRemainder p a b f q r u v = true) :
    asPoly p f ∣ asPoly p a * asPoly p b - asPoly p r := by
  let G := toPoly id a * toPoly id b + C p * toPoly id u
  let H := toPoly id f * toPoly id q + toPoly id r + C p * toPoly id v
  let B := G.eval 1 + H.eval 1 + 2
  have he : G.eval B = H.eval B := by
    have hb : B = Nat.ofDigits 1 a * Nat.ofDigits 1 b + p * Nat.ofDigits 1 u +
        Nat.ofDigits 1 f * Nat.ofDigits 1 q + Nat.ofDigits 1 r + p * Nat.ofDigits 1 v + 2 := by
      dsimp [B,G,H]
      simp only [eval_add,eval_mul,eval_C,eval_toPoly]
      omega
    simpa only [G,H,eval_add,eval_mul,eval_C,eval_toPoly,hb] using (beq_iff_eq.mp h)
  have hGH : G = H := eq_of_packed G H B (max G.natDegree H.natDegree + 1)
    (by dsimp [B]; omega) (by omega) (by omega) (by dsimp [B]; omega) (by dsimp [B]; omega) he
  have hh := congrArg (Polynomial.map (Nat.castRingHom (ZMod p))) hGH
  simp only [G,H,Polynomial.map_add,Polynomial.map_mul,map_C,
    map_toPoly,Nat.coe_castRingHom, ZMod.natCast_self,C_0,zero_mul,add_zero] at hh
  exact ⟨asPoly p q, sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hh)⟩

end ShiftedPascal.Dense
