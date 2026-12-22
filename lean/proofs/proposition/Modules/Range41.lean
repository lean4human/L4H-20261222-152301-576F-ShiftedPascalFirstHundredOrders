import Order41
import Order42
import Order43
import Order44
import Order45
import Order46
import Order47
import Order48
import Order49
import Order50
open Polynomial ShiftedPascal

theorem ShiftedPascal.range41 (n : ℕ) (hmin : 41 ≤ n) (hmax : n ≤ 50) :
    Irreducible (pascal ℚ n).charpoly := by
  interval_cases n
  · exact ShiftedPascal.Order41.order
  · exact ShiftedPascal.Order42.order
  · exact ShiftedPascal.Order43.order
  · exact ShiftedPascal.Order44.order
  · exact ShiftedPascal.Order45.order
  · exact ShiftedPascal.Order46.order
  · exact ShiftedPascal.Order47.order
  · exact ShiftedPascal.Order48.order
  · exact ShiftedPascal.Order49.order
  · exact ShiftedPascal.Order50.order
