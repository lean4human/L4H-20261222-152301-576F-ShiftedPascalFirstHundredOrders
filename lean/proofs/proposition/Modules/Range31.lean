import Order31
import Order32
import Order33
import Order34
import Order35
import Order36
import Order37
import Order38
import Order39
import Order40
open Polynomial ShiftedPascal

theorem ShiftedPascal.range31 (n : ℕ) (hmin : 31 ≤ n) (hmax : n ≤ 40) :
    Irreducible (pascal ℚ n).charpoly := by
  interval_cases n
  · exact ShiftedPascal.Order31.order
  · exact ShiftedPascal.Order32.order
  · exact ShiftedPascal.Order33.order
  · exact ShiftedPascal.Order34.order
  · exact ShiftedPascal.Order35.order
  · exact ShiftedPascal.Order36.order
  · exact ShiftedPascal.Order37.order
  · exact ShiftedPascal.Order38.order
  · exact ShiftedPascal.Order39.order
  · exact ShiftedPascal.Order40.order
