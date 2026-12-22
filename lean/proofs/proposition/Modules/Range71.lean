import Order71
import Order72
import Order73
import Order74
import Order75
import Order76
import Order77
import Order78
import Order79
import Order80
open Polynomial ShiftedPascal

theorem ShiftedPascal.range71 (n : ℕ) (hmin : 71 ≤ n) (hmax : n ≤ 80) :
    Irreducible (pascal ℚ n).charpoly := by
  interval_cases n
  · exact ShiftedPascal.Order71.order
  · exact ShiftedPascal.Order72.order
  · exact ShiftedPascal.Order73.order
  · exact ShiftedPascal.Order74.order
  · exact ShiftedPascal.Order75.order
  · exact ShiftedPascal.Order76.order
  · exact ShiftedPascal.Order77.order
  · exact ShiftedPascal.Order78.order
  · exact ShiftedPascal.Order79.order
  · exact ShiftedPascal.Order80.order
