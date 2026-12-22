import Target
import Range1
import Range11
import Range21
import Range31
import Range41
import Range51
import Range61
import Range71
import Range81
import Range91

open Polynomial ShiftedPascal

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n hmin hmax
  change Irreducible (pascal ℚ n).charpoly
  by_cases h1 : n ≤ 10
  · exact range1 n (by omega) h1
  by_cases h11 : n ≤ 20
  · exact range11 n (by omega) h11
  by_cases h21 : n ≤ 30
  · exact range21 n (by omega) h21
  by_cases h31 : n ≤ 40
  · exact range31 n (by omega) h31
  by_cases h41 : n ≤ 50
  · exact range41 n (by omega) h41
  by_cases h51 : n ≤ 60
  · exact range51 n (by omega) h51
  by_cases h61 : n ≤ 70
  · exact range61 n (by omega) h61
  by_cases h71 : n ≤ 80
  · exact range71 n (by omega) h71
  by_cases h81 : n ≤ 90
  · exact range81 n (by omega) h81
  exact range91 n (by omega) hmax
