import PackedCertificate

namespace ShiftedPascal.Dense

def smallDigits (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | steps+1, n => (n % base) :: smallDigits base steps (n / base)

def encoded (base : ℕ) : ℕ → ℕ → Digits
  | 0, n => .leaf (smallDigits base 8 n)
  | depth+1, n =>
    let offset := base^(8 * 2^depth)
    .join (encoded base depth (n % offset)) (encoded base depth (n / offset))

def encodedSized (base : ℕ) : ℕ → ℕ → ℕ → Digits
  | 0, size, n => .leaf (smallDigits base size n)
  | depth+1, size, n =>
    let width := size / 2
    let offset := base^width
    .join (encodedSized base depth width (n % offset))
      (encodedSized base depth (size-width) (n / offset))

end ShiftedPascal.Dense
