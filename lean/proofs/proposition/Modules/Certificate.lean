import Remainders
import FiniteFieldFactors
import FactorDegrees
import ModularDegrees

open Polynomial
namespace ShiftedPascal.Dense

def deg (a : List ℕ) : ℕ := a.length-1

def checkFactor (p : ℕ) (f : List ℕ) : Bool :=
  (f.getLast? == some 1) &&
  (0 < deg f) &&
  (remainder p f (subtract p (frobenius p f (deg f)) [0,1]) == []) &&
  (List.range (deg f / 2 + 1)).all
    (fun d => if 0 < d ∧ d ∣ deg f then
      coprime p f (subtract p (frobenius p f d) [0,1]) else true)

theorem toPoly_X (p : ℕ) : asPoly p [0,1] = X := by simp [asPoly,toPoly]

theorem frobenius_difference (p : ℕ) [NeZero p] (f : List ℕ) (d : ℕ) :
    asPoly p f ∣ (X : (ZMod p)[X])^(p^d)-X -
      asPoly p (subtract p (frobenius p f d) [0,1]) := by
  rw [toPoly_subtract, toPoly_X]
  convert frobenius_congr p f d using 1; ring

theorem checkFactor_sound (p : ℕ) [Fact p.Prime] (f : List ℕ)
    (h : checkFactor p f = true) : (asPoly p f).Monic ∧ Irreducible (asPoly p f) ∧
      (asPoly p f).natDegree = deg f := by
  simp only [checkFactor, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hl, hpos⟩, hF⟩, hcop⟩ := h
  obtain ⟨hm, hdeg⟩ := toPoly_getLast_monic (fun n => n : ℕ → ZMod p) hl (by simp)
  refine ⟨hm, ?_, hdeg⟩
  apply finite_field_irreducible_of_frobenius hm (by rwa [hdeg])
  · have hr := remainder_congr p f (subtract p (frobenius p f (deg f)) [0,1])
    rw [hF] at hr
    simp only [asPoly, toPoly, sub_zero] at hr
    have hd := dvd_add (frobenius_difference p f (deg f)) hr
    simpa [deg, hdeg, asPoly, toPoly] using hd
  · intro d hdp hdl hdiv
    have hdle : d ≤ deg f / 2 := by simpa [deg, hdeg] using hdl
    have hc := hcop d (List.mem_range.mpr (by omega))
    rw [ite_eq_left ⟨hdp, by simpa [deg, hdeg] using hdiv⟩] at hc
    have hi := coprime_sound p f (subtract p (frobenius p f d) [0,1]) hc
    obtain ⟨q,hq⟩ := frobenius_difference p f d
    rw [show (X : (ZMod p)[X])^(p^d) - X =
      asPoly p (subtract p (frobenius p f d) [0,1]) + asPoly p f * q by
        exact (sub_eq_iff_eq_add.mp hq).trans (add_comm _ _)]
    exact (hi.symm.add_mul_left_left q).symm

def factorsProduct (p : ℕ) : List (List ℕ) → List ℕ
  | [] => [1]
  | f :: fs => trim (mul p f (factorsProduct p fs))

theorem factorsProduct_sound (p : ℕ) (fs : List (List ℕ)) :
    asPoly p (factorsProduct p fs) = (fs.map (asPoly p)).prod := by
  induction fs with
  | nil => simp [factorsProduct,asPoly,toPoly]
  | cons f fs ih =>
    change asPoly p (trim (mul p f (factorsProduct p fs))) =
      (asPoly p f) * (fs.map (asPoly p)).prod
    rw [asPoly_trim]
    change toPoly (fun n => n : ℕ → ZMod p) (mul p f (factorsProduct p fs)) = _
    rw [toPoly_mul]
    change asPoly p f * asPoly p (factorsProduct p fs) = _
    rw [ih]

def checkReduction (p n : ℕ) (fs : List (List ℕ)) : Bool :=
  fs.all (checkFactor p) && (factorsProduct p fs == coefficients p n)

theorem checkReduction_sound (p n : ℕ) [Fact p.Prime] (fs : List (List ℕ))
    (h : checkReduction p n fs = true) {q : (ZMod p)[X]} (hq : q.Monic)
    (hdiv : q ∣ (pascal (ZMod p) n).charpoly) :
    q.natDegree ∈ possibleDegrees (fs.map deg) := by
  simp only [checkReduction, Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨hf,he⟩ := h
  have hprod := factorsProduct_sound p fs
  rw [he,toPoly_coefficients] at hprod
  have hfactor : ∀ g ∈ fs.map (asPoly p), g.Monic ∧ Irreducible g := by
    intro g hg
    obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hg
    exact ⟨(checkFactor_sound p f (hf f hf')).1,(checkFactor_sound p f (hf f hf')).2.1⟩
  have hmem := divisor_degree_of_factorization hq hdiv _ hfactor hprod.symm
  rw [List.map_map] at hmem
  have hdegs : (fs.map (natDegree ∘ asPoly p)) = fs.map deg := by
    apply List.map_congr_left
    intro f hmem'
    exact (checkFactor_sound p f (hf f hmem')).2.2
  rwa [hdegs] at hmem

end ShiftedPascal.Dense
