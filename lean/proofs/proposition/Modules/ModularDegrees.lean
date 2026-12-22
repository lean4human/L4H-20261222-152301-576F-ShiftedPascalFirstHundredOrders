import Mathlib

open Polynomial

namespace ShiftedPascal

/-- Monic integral factors keep their degrees over every residue field. -/
theorem irreducible_of_modular_degree_exclusions {P : ℤ[X]} (hP : P.Monic)
    (hpos : 0 < P.natDegree)
    (exclude : ∀ d, 0 < d → d ≤ P.natDegree / 2 →
      ∃ p : ℕ, ∃ _hp : Fact p.Prime,
        ∀ Q : (ZMod p)[X], Q.Monic → Q ∣ P.map (Int.castRingHom (ZMod p)) →
          Q.natDegree ≠ d) :
    Irreducible (P.map (algebraMap ℤ ℚ)) := by
  apply (hP.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  have hPone : P ≠ 1 := by
    intro he
    simp [he] at hpos
  refine (hP.irreducible_iff_lt_natDegree_lt hPone).mpr ?_
  intro Q hQ hQmem hQdvd
  obtain ⟨hQpos,hQdeg⟩ := Finset.mem_Ioc.mp hQmem
  obtain ⟨p,hp,h⟩ := exclude Q.natDegree hQpos hQdeg
  let φ : ℤ →+* ZMod p := Int.castRingHom _
  exact h (Q.map φ) (hQ.map φ)
    (_root_.map_dvd (Polynomial.mapRingHom φ) hQdvd) (hQ.natDegree_map φ)

end ShiftedPascal
