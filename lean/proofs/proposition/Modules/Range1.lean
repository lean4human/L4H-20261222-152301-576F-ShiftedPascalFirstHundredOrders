import FirstOrders
import Orders6To10
open Polynomial ShiftedPascal

theorem ShiftedPascal.range1 (n : ℕ) (hmin : 1 ≤ n) (hmax : n ≤ 10) :
    Irreducible (pascal ℚ n).charpoly := by
  interval_cases n
  · exact order1
  · exact order2
  · exact order3
  · exact order4
  · exact order5
  · exact order6
  · exact order7
  · exact order8
  · exact order9
  · exact order10
