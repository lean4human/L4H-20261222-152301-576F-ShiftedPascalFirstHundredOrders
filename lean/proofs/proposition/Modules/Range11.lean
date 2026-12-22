import Orders11To15
import Orders16To20
open Polynomial ShiftedPascal

theorem ShiftedPascal.range11 (n : ℕ) (hmin : 11 ≤ n) (hmax : n ≤ 20) :
    Irreducible (pascal ℚ n).charpoly := by
  interval_cases n
  · exact order11
  · exact order12
  · exact order13
  · exact order14
  · exact order15
  · exact order16
  · exact order17
  · exact order18
  · exact order19
  · exact order20
