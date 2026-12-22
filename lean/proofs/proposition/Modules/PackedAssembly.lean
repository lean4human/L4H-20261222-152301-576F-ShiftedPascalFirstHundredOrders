import Assembly
import PackedCertificate
open Polynomial

namespace ShiftedPascal.Dense

theorem certifyReduction (n p : ℕ) (fs : List (List ℕ)) (row : List ℕ)
    (hrow : iterateDiff p n [1] = row) (hprod : factorsProduct p fs = row) :
    factorsProduct p fs = iterateDiff p n [1] := hprod.trans hrow.symm

theorem certifyProductStep (p : ℕ) (f : List ℕ) (fs : List (List ℕ)) (prod whole : List ℕ)
    (h : factorsProduct p fs = prod)
    (hNext : trim (mul p f prod) = whole) :
    factorsProduct p (f :: fs) = whole := by
  change trim (mul p f (factorsProduct p fs)) = _
  rwa [h]

theorem certifiedToList (p n : ℕ) (f : Digits) (a : List ℕ)
    (hList : f.flat = a) (hn : deg a = n)
    (h : (asPoly p f.flat).Monic ∧ Irreducible (asPoly p f.flat) ∧
      (asPoly p f.flat).natDegree = n) :
    (asPoly p a).Monic ∧ Irreducible (asPoly p a) ∧ (asPoly p a).natDegree = deg a := by
  rwa [hn, ← hList]

end ShiftedPascal.Dense
