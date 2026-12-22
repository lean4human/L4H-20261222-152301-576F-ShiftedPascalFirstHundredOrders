import Order91
import Order92
import Order93
import Order94
import Order95
import Order96
import Order97
import Order98
import Order99
import Order100
open Polynomial ShiftedPascal

theorem ShiftedPascal.range91 (n : ℕ) (hmin : 91 ≤ n) (hmax : n ≤ 100) :
    Irreducible (pascal ℚ n).charpoly := by
  interval_cases n
  · exact ShiftedPascal.Order91.order
  · exact ShiftedPascal.Order92.order
  · exact ShiftedPascal.Order93.order
  · exact ShiftedPascal.Order94.order
  · exact ShiftedPascal.Order95.order
  · exact ShiftedPascal.Order96.order
  · exact ShiftedPascal.Order97.order
  · exact ShiftedPascal.Order98.order
  · exact ShiftedPascal.Order99.order
  · exact ShiftedPascal.Order100.order
