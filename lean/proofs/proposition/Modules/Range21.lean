import Order21
import Order22
import Order23
import Order24
import Order25
import Order26
import Order27
import Order28
import Order29
import Order30
open Polynomial ShiftedPascal

theorem ShiftedPascal.range21 (n : ℕ) (hmin : 21 ≤ n) (hmax : n ≤ 30) :
    Irreducible (pascal ℚ n).charpoly := by
  interval_cases n
  · exact ShiftedPascal.Order21.order
  · exact ShiftedPascal.Order22.order
  · exact ShiftedPascal.Order23.order
  · exact ShiftedPascal.Order24.order
  · exact ShiftedPascal.Order25.order
  · exact ShiftedPascal.Order26.order
  · exact ShiftedPascal.Order27.order
  · exact ShiftedPascal.Order28.order
  · exact ShiftedPascal.Order29.order
  · exact ShiftedPascal.Order30.order
