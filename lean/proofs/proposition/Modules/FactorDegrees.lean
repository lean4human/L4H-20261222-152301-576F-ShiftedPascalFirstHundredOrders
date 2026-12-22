import Mathlib

open Polynomial UniqueFactorizationMonoid

namespace ShiftedPascal

def possibleDegrees : List ℕ → Finset ℕ
  | [] => {0}
  | d :: ds => possibleDegrees ds ∪ (possibleDegrees ds).image (d + ·)

theorem mem_possibleDegrees_of_le {D : List ℕ} {s : Multiset ℕ} (hs : s ≤ (D : Multiset ℕ)) :
    s.sum ∈ possibleDegrees D := by
  induction D generalizing s with
  | nil =>
    have : s = 0 := by simpa using hs
    simp [possibleDegrees,this]
  | cons d D ih =>
    by_cases hd : d ∈ s
    · have hs' : s.erase d ≤ (D : Multiset ℕ) := by
        apply (Multiset.cons_le_cons_iff d).mp
        simpa [Multiset.cons_erase hd] using hs
      have hsum : s.sum = d + (s.erase d).sum := by
        rw [← Multiset.sum_cons,Multiset.cons_erase hd]
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,ih hs',hsum.symm⟩))
    · have hs' : s ≤ (D : Multiset ℕ) := by
        apply Multiset.le_iff_count.mpr
        intro a
        have h := (Multiset.le_iff_count.mp hs) a
        change Multiset.count a (d ::ₘ ↑D) ≥ Multiset.count a s at h
        by_cases he : a = d
        · subst a
          have hn : s.count d = 0 := Multiset.count_eq_zero.mpr hd
          simp [hn]
        · rwa [Multiset.count_cons_of_ne he] at h
      exact Finset.mem_union.mpr (Or.inl (ih hs'))

theorem divisor_degree_of_factorization {K : Type} [Field K]
    {f q : K[X]} (hq : q.Monic) (hqd : q ∣ f)
    (factors : List K[X]) (hfactors : ∀ g ∈ factors, g.Monic ∧ Irreducible g)
    (hfactor : factors.prod = f) :
    q.natDegree ∈ possibleDegrees (factors.map natDegree) := by
  classical
  have hsum (p : K[X]) (hp : p ≠ 0) :
      ((normalizedFactors p).map natDegree).sum = p.natDegree := by
    rw [← natDegree_multiset_prod]
    · have h := congrArg Polynomial.natDegree (leadingCoeff_mul_prod_normalizedFactors p)
      rwa [natDegree_C_mul (leadingCoeff_ne_zero.mpr hp)] at h
    · intro hz
      exact (irreducible_of_normalized_factor 0 hz).ne_zero rfl
  have hfac (L : List K[X]) (hL : ∀ g ∈ L, g.Monic ∧ Irreducible g) :
      L.prod ≠ 0 ∧ normalizedFactors L.prod = (L : Multiset K[X]) := by
    induction L with
    | nil => simp
    | cons g L ih =>
      obtain ⟨hm,hirr⟩ := hL g (by simp)
      obtain ⟨hne,hL'⟩ := ih (fun g hg => hL g (List.mem_cons_of_mem _ hg))
      refine ⟨mul_ne_zero hm.ne_zero hne,?_⟩
      rw [List.prod_cons,normalizedFactors_mul hm.ne_zero hne,
        normalizedFactors_irreducible hirr,hm.normalize_eq_self,hL']
      rfl
  obtain ⟨hf0,hf⟩ := hfac factors hfactors
  rw [hfactor] at hf0 hf
  obtain ⟨r,hr⟩ := hqd
  have hr0 : r ≠ 0 := by
    intro e
    exact hf0 (by simp [hr,e])
  have hle : normalizedFactors q ≤ (factors : Multiset K[X]) := by
    rw [← hf,hr,normalizedFactors_mul hq.ne_zero hr0]
    exact Multiset.le_add_right _ _
  have hm := Multiset.map_le_map (f := natDegree) hle
  have he : ((factors : Multiset K[X]).map natDegree) = (factors.map natDegree : Multiset ℕ) := rfl
  rw [he] at hm
  have h := mem_possibleDegrees_of_le hm
  rwa [hsum q hq.ne_zero] at h

end ShiftedPascal
