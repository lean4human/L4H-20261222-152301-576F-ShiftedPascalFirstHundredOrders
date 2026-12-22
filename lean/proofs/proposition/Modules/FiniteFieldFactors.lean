import Mathlib

open Polynomial

namespace ShiftedPascal

theorem finite_field_irreducible_of_frobenius {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hf : f.Monic) (hpos : 0 < f.natDegree)
    (hF : f ∣ X ^ (p ^ f.natDegree) - X)
    (hexclude : ∀ d, 0 < d → d ≤ f.natDegree/2 → d ∣ f.natDegree →
      IsCoprime f (X ^ (p^d) - X)) :
    Irreducible f := by
  have hf1 : f ≠ 1 := fun h => by simp [h] at hpos
  apply (hf.irreducible_iff_lt_natDegree_lt hf1).mpr
  intro q hq hqmem hqd
  obtain ⟨hqp,hqle⟩ := Finset.mem_Ioc.mp hqmem
  obtain ⟨g,hg,hgd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hqp
  have hgdeg := hg.natDegree_pos
  have hgle : g.natDegree ≤ f.natDegree / 2 :=
    (Polynomial.natDegree_le_of_dvd hgd hq.ne_zero).trans hqle
  have hgf := hgd.trans hqd
  have hc : Nat.card (ZMod p) = p := by simp [Nat.card_eq_fintype_card]
  have hdiv : g.natDegree ∣ f.natDegree := by
    apply hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    rw [hc]
    exact hgf.trans hF
  have hgF : g ∣ X ^ (p ^ g.natDegree) - X := by
    have h := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl g.natDegree)
    rwa [hc] at h
  exact hg.not_isUnit ((hexclude g.natDegree hgdeg hgle hdiv).isUnit_of_dvd' hgf hgF)

end ShiftedPascal
