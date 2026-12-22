import Order61
import Order62
import Order63
import Order64
import Order65
import Order66
import Order67
import Order68
import Order69
import Order70
open Polynomial ShiftedPascal

theorem ShiftedPascal.range61 (n : ℕ) (hmin : 61 ≤ n) (hmax : n ≤ 70) :
    Irreducible (pascal ℚ n).charpoly := by
  interval_cases n
  · exact ShiftedPascal.Order61.order
  · exact ShiftedPascal.Order62.order
  · exact ShiftedPascal.Order63.order
  · exact ShiftedPascal.Order64.order
  · exact ShiftedPascal.Order65.order
  · exact ShiftedPascal.Order66.order
  · exact ShiftedPascal.Order67.order
  · exact ShiftedPascal.Order68.order
  · exact ShiftedPascal.Order69.order
  · exact ShiftedPascal.Order70.order
