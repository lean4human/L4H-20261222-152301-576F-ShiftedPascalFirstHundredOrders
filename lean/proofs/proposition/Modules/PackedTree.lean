import Packed

open Polynomial

namespace ShiftedPascal.Dense

inductive Digits
  | leaf (digits : List ℕ)
  | join (left right : Digits)

def Digits.flat : Digits → List ℕ
  | .leaf a => a
  | .join a b => a.flat ++ b.flat

def Digits.width : Digits → ℕ
  | .leaf a => a.length
  | .join a b => a.width + b.width

theorem Digits.width_flat (a : Digits) : a.width = a.flat.length := by
  induction a with
  | leaf a => rfl
  | join a b ha hb => simp only [width,flat,List.length_append,ha,hb]

def Digits.pack (base : ℕ) : Digits → ℕ
  | .leaf a => Nat.ofDigits base a
  | .join a b => a.pack base + base^a.width * b.pack base

theorem Digits.pack_flat (base : ℕ) (a : Digits) : a.pack base = Nat.ofDigits base a.flat := by
  induction a with
  | leaf a => rfl
  | join a b ha hb => simp only [pack,flat,width_flat,Nat.ofDigits_append,ha,hb]

def verifyMul (p : ℕ) (a b f q r u v : Digits) : Bool :=
  let base := a.pack 1 * b.pack 1 + p * u.pack 1 + f.pack 1 * q.pack 1 +
    r.pack 1 + p * v.pack 1 + 2
  a.pack base * b.pack base + p * u.pack base ==
    f.pack base * q.pack base + r.pack base + p * v.pack base

theorem verifyMul_sound (p : ℕ) (a b f q r u v : Digits) (h : verifyMul p a b f q r u v = true) :
    asPoly p f.flat ∣ asPoly p a.flat * asPoly p b.flat - asPoly p r.flat :=
  checkMulRemainder_sound p a.flat b.flat f.flat q.flat r.flat u.flat v.flat
    (by simpa only [verifyMul, Digits.pack_flat, checkMulRemainder] using h)

end ShiftedPascal.Dense
