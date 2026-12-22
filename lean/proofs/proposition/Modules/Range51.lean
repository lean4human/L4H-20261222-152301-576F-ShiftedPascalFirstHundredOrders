import Order51
import Order52
import Order53
import Order54
import Order55
import Order56
import Order57
import Order58
import Order59
import Order60
open Polynomial ShiftedPascal

theorem ShiftedPascal.range51 (n : ℕ) (hmin : 51 ≤ n) (hmax : n ≤ 60) :
    Irreducible (pascal ℚ n).charpoly := by
  interval_cases n
  · exact ShiftedPascal.Order51.order
  · exact ShiftedPascal.Order52.order
  · exact ShiftedPascal.Order53.order
  · exact ShiftedPascal.Order54.order
  · exact ShiftedPascal.Order55.order
  · exact ShiftedPascal.Order56.order
  · exact ShiftedPascal.Order57.order
  · exact ShiftedPascal.Order58.order
  · exact ShiftedPascal.Order59.order
  · exact ShiftedPascal.Order60.order
