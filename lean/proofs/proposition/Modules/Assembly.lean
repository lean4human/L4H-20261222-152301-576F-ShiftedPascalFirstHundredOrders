import Certificate
import DiffList

open Polynomial

namespace ShiftedPascal.Dense

def allowDegree (d : ℕ) : List ℕ → Bool
  | [] => d == 0
  | i :: is => allowDegree d is || (i ≤ d && allowDegree (d-i) is)

theorem allowDegree_iff (d : ℕ) (is : List ℕ) :
    allowDegree d is = true ↔ d ∈ possibleDegrees is := by
  induction is generalizing d with
  | nil => simp [allowDegree,possibleDegrees]
  | cons i is ih =>
    rw [allowDegree,possibleDegrees]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Finset.mem_union,
      Finset.mem_image,ih]
    constructor
    · rintro (h | ⟨hle, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨d-i, hm, by omega⟩
    · rintro (h | ⟨j,hj,rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by simpa using hj⟩

theorem reduction_from_witness (n p : ℕ) [Fact p.Prime] (fs : List (List ℕ))
    (h : ∀ f ∈ fs, (asPoly p f).Monic ∧ Irreducible (asPoly p f) ∧ (asPoly p f).natDegree = deg f)
    (hprod : factorsProduct p fs = iterateDiff p n [1]) {q : (ZMod p)[X]}
    (hq : q.Monic) (hdiv : q ∣ (pascal (ZMod p) n).charpoly) :
    allowDegree q.natDegree (fs.map deg) = true := by
  apply (allowDegree_iff _ _).mpr
  have hprod' := factorsProduct_sound p fs
  rw [hprod,iterateDiff_coeff] at hprod'
  have hfactor : ∀ g ∈ fs.map (asPoly p), g.Monic ∧ Irreducible g := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact ⟨(h f hf).1,(h f hf).2.1⟩
  have hmem := divisor_degree_of_factorization hq hdiv _ hfactor hprod'.symm
  rw [List.map_map] at hmem
  have hdegs : (fs.map (natDegree ∘ asPoly p)) = fs.map deg := by
    apply List.map_congr_left
    intro f hf
    exact (h f hf).2.2
  rwa [hdegs] at hmem

abbrev Witness := ℕ × List (List ℕ)

def excludes (d : ℕ) (w : Witness) : Bool := !(allowDegree d (w.2.map deg))

theorem certifyOrderOfFactors (n : ℕ) (hn : 0 < n) (witnesses : List Witness)
    (valid : ∀ w ∈ witnesses, Nat.Prime w.1 ∧
      (∀ f ∈ w.2, (asPoly w.1 f).Monic ∧ Irreducible (asPoly w.1 f) ∧ (asPoly w.1 f).natDegree = deg f) ∧
      factorsProduct w.1 w.2 = iterateDiff w.1 n [1])
    (coverage : (List.range (n/2+1)).all (fun d => (d == 0) || witnesses.any (excludes d)) = true) :
    Irreducible (pascal ℚ n).charpoly := by
  have hd : (pascal ℤ n).charpoly.natDegree = n := by simp
  rw [← pascal_charpoly_cast]
  apply irreducible_of_modular_degree_exclusions (Matrix.charpoly_monic _) (by rwa [hd])
  intro d hpos hle
  rw [hd] at hle
  have hc := (List.all_eq_true.mp coverage) d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,beq_iff_eq] at hc
  obtain h | h := hc
  · omega
  · obtain ⟨w,hw,he⟩ := List.any_eq_true.mp h
    obtain ⟨hp,hf,hprod⟩ := valid w hw
    refine ⟨w.1,⟨hp⟩,?_⟩
    have : Fact w.1.Prime := ⟨hp⟩
    intro q hq hqd hdeg
    rw [← Matrix.charpoly_map,pascal_map] at hqd
    have hposs := reduction_from_witness n w.1 w.2 hf hprod hq hqd
    simp only [excludes] at he
    rw [hdeg] at hposs
    rw [hposs] at he
    cases he

theorem certifyOrder (n : ℕ) (hn : 0 < n) (witnesses : List Witness)
    (valid : ∀ w ∈ witnesses, Nat.Prime w.1 ∧
      (∀ f ∈ w.2, checkFactor w.1 f = true) ∧
      factorsProduct w.1 w.2 = iterateDiff w.1 n [1])
    (coverage : (List.range (n/2+1)).all (fun d => (d == 0) || witnesses.any (excludes d)) = true) :
    Irreducible (pascal ℚ n).charpoly := by
  apply certifyOrderOfFactors n hn witnesses ?_ coverage
  intro w hw
  obtain ⟨hp,hf,hprod⟩ := valid w hw
  have : Fact w.1.Prime := ⟨hp⟩
  exact ⟨hp, fun f h => checkFactor_sound w.1 f (hf f h), hprod⟩

end ShiftedPascal.Dense
