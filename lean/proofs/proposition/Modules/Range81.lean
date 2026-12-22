import Order81
import Order82
import Order83
import Order84
import Order85
import Order86
import Order87
import Order88
import Order89
import Order90
open Polynomial ShiftedPascal

theorem ShiftedPascal.range81 (n : ℕ) (hmin : 81 ≤ n) (hmax : n ≤ 90) :
    Irreducible (pascal ℚ n).charpoly := by
  interval_cases n
  · exact ShiftedPascal.Order81.order
  · exact ShiftedPascal.Order82.order
  · exact ShiftedPascal.Order83.order
  · exact ShiftedPascal.Order84.order
  · exact ShiftedPascal.Order85.order
  · exact ShiftedPascal.Order86.order
  · exact ShiftedPascal.Order87.order
  · exact ShiftedPascal.Order88.order
  · exact ShiftedPascal.Order89.order
  · exact ShiftedPascal.Order90.order
