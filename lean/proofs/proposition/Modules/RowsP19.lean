import DiffList
open ShiftedPascal.Dense
namespace RowsP19
def row0 : List ℕ := [1]
theorem rowChecked0 : iterateDiff 19 0 [1] = row0 := rfl
def row1 : List ℕ := [18, 1]
theorem rowChecked1 : iterateDiff 19 1 [1] = row1 := by
  exact iterateDiff_step_at 19 0 1 [1] row0 row1 (by decide) rowChecked0 (by decide)

def row2 : List ℕ := [1, 16, 1]
theorem rowChecked2 : iterateDiff 19 2 [1] = row2 := by
  exact iterateDiff_step_at 19 1 2 [1] row1 row2 (by decide) rowChecked1 (by decide)

def row3 : List ℕ := [18, 7, 13, 1]
theorem rowChecked3 : iterateDiff 19 3 [1] = row3 := by
  exact iterateDiff_step_at 19 2 3 [1] row2 row3 (by decide) rowChecked2 (by decide)

def row4 : List ℕ := [1, 4, 6, 9, 1]
theorem rowChecked4 : iterateDiff 19 4 [1] = row4 := by
  exact iterateDiff_step_at 19 3 4 [1] row3 row4 (by decide) rowChecked3 (by decide)

def row5 : List ℕ := [18, 12, 5, 8, 4, 1]
theorem rowChecked5 : iterateDiff 19 5 [1] = row5 := by
  exact iterateDiff_step_at 19 4 5 [1] row4 row5 (by decide) rowChecked4 (by decide)

def row6 : List ℕ := [1, 13, 16, 11, 7, 17, 1]
theorem rowChecked6 : iterateDiff 19 6 [1] = row6 := by
  exact iterateDiff_step_at 19 5 6 [1] row5 row6 (by decide) rowChecked5 (by decide)

def row7 : List ℕ := [18, 13, 3, 10, 14, 0, 10, 1]
theorem rowChecked7 : iterateDiff 19 7 [1] = row7 := by
  exact iterateDiff_step_at 19 6 7 [1] row6 row7 (by decide) rowChecked6 (by decide)

def row8 : List ℕ := [1, 11, 4, 1, 16, 14, 6, 2, 1]
theorem rowChecked8 : iterateDiff 19 8 [1] = row8 := by
  exact iterateDiff_step_at 19 7 8 [1] row7 row8 (by decide) rowChecked7 (by decide)

def row9 : List ℕ := [18, 17, 18, 0, 16, 8, 10, 9, 12, 1]
theorem rowChecked9 : iterateDiff 19 9 [1] = row9 := by
  exact iterateDiff_step_at 19 8 9 [1] row8 row9 (by decide) rowChecked8 (by decide)

def row10 : List ℕ := [1, 3, 1, 18, 15, 6, 14, 14, 15, 2, 1]
theorem rowChecked10 : iterateDiff 19 10 [1] = row10 := by
  exact iterateDiff_step_at 19 9 10 [1] row9 row10 (by decide) rowChecked9 (by decide)

def row11 : List ℕ := [18, 14, 0, 5, 0, 17, 3, 16, 12, 14, 10, 1]
theorem rowChecked11 : iterateDiff 19 11 [1] = row11 := by
  exact iterateDiff_step_at 19 10 11 [1] row10 row11 (by decide) rowChecked10 (by decide)

def row12 : List ℕ := [1, 9, 14, 18, 5, 12, 15, 8, 3, 5, 18, 17, 1]
theorem rowChecked12 : iterateDiff 19 12 [1] = row12 := by
  exact iterateDiff_step_at 19 11 12 [1] row11 row12 (by decide) rowChecked11 (by decide)

def row13 : List ℕ := [18, 2, 5, 18, 12, 9, 2, 8, 0, 10, 16, 4, 4, 1]
theorem rowChecked13 : iterateDiff 19 13 [1] = row13 := by
  exact iterateDiff_step_at 19 12 13 [1] row12 row13 (by decide) rowChecked12 (by decide)

def row14 : List ℕ := [1, 14, 6, 9, 15, 15, 14, 14, 8, 14, 5, 6, 9, 9, 1]
theorem rowChecked14 : iterateDiff 19 14 [1] = row14 := by
  exact iterateDiff_step_at 19 13 14 [1] row13 row14 (by decide) rowChecked13 (by decide)

def row15 : List ℕ := [18, 11, 15, 8, 10, 1, 12, 16, 18, 1, 16, 9, 3, 16, 13, 1]
theorem rowChecked15 : iterateDiff 19 15 [1] = row15 := by
  exact iterateDiff_step_at 19 14 15 [1] row14 row15 (by decide) rowChecked14 (by decide)

def row16 : List ℕ := [1, 15, 4, 2, 15, 4, 12, 17, 6, 8, 15, 3, 8, 7, 11, 16, 1]
theorem rowChecked16 : iterateDiff 19 16 [1] = row16 := by
  exact iterateDiff_step_at 19 15 16 [1] row15 row16 (by decide) rowChecked15 (by decide)

def row17 : List ℕ := [18, 9, 3, 15, 3, 10, 15, 9, 1, 2, 14, 17, 13, 5, 13, 2, 18, 1]
theorem rowChecked17 : iterateDiff 19 17 [1] = row17 := by
  exact iterateDiff_step_at 19 16 17 [1] row16 row17 (by decide) rowChecked16 (by decide)

def row18 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked18 : iterateDiff 19 18 [1] = row18 := by
  exact iterateDiff_step_at 19 17 18 [1] row17 row18 (by decide) rowChecked17 (by decide)

def row19 : List ℕ := [18, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked19 : iterateDiff 19 19 [1] = row19 := by
  exact iterateDiff_step_at 19 18 19 [1] row18 row19 (by decide) rowChecked18 (by decide)

def row20 : List ℕ := [1, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 1]
theorem rowChecked20 : iterateDiff 19 20 [1] = row20 := by
  exact iterateDiff_step_at 19 19 20 [1] row19 row20 (by decide) rowChecked19 (by decide)

def row21 : List ℕ := [18, 7, 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16, 1]
theorem rowChecked21 : iterateDiff 19 21 [1] = row21 := by
  exact iterateDiff_step_at 19 20 21 [1] row20 row21 (by decide) rowChecked20 (by decide)

def row22 : List ℕ := [1, 4, 6, 9, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 7, 13, 1]
theorem rowChecked22 : iterateDiff 19 22 [1] = row22 := by
  exact iterateDiff_step_at 19 21 22 [1] row21 row22 (by decide) rowChecked21 (by decide)

def row23 : List ℕ := [18, 12, 5, 8, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 6, 9, 1]
theorem rowChecked23 : iterateDiff 19 23 [1] = row23 := by
  exact iterateDiff_step_at 19 22 23 [1] row22 row23 (by decide) rowChecked22 (by decide)

def row24 : List ℕ := [1, 13, 16, 11, 7, 17, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 12, 5, 8, 4, 1]
theorem rowChecked24 : iterateDiff 19 24 [1] = row24 := by
  exact iterateDiff_step_at 19 23 24 [1] row23 row24 (by decide) rowChecked23 (by decide)

def row25 : List ℕ := [18, 13, 3, 10, 14, 0, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 13, 16, 11, 7, 17, 1]
theorem rowChecked25 : iterateDiff 19 25 [1] = row25 := by
  exact iterateDiff_step_at 19 24 25 [1] row24 row25 (by decide) rowChecked24 (by decide)

def row26 : List ℕ := [1, 11, 4, 1, 16, 14, 6, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 13, 3, 10, 14, 0, 10, 1]
theorem rowChecked26 : iterateDiff 19 26 [1] = row26 := by
  exact iterateDiff_step_at 19 25 26 [1] row25 row26 (by decide) rowChecked25 (by decide)

def row27 : List ℕ := [18, 17, 18, 0, 16, 8, 10, 9, 12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 4, 1, 16, 14, 6, 2, 1]
theorem rowChecked27 : iterateDiff 19 27 [1] = row27 := by
  exact iterateDiff_step_at 19 26 27 [1] row26 row27 (by decide) rowChecked26 (by decide)

def row28 : List ℕ := [1, 3, 1, 18, 15, 6, 14, 14, 15, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 18, 17, 18, 0, 16, 8, 10, 9, 12, 1]
theorem rowChecked28 : iterateDiff 19 28 [1] = row28 := by
  exact iterateDiff_step_at 19 27 28 [1] row27 row28 (by decide) rowChecked27 (by decide)

def row29 : List ℕ := [18, 14, 0, 5, 0, 17, 3, 16, 12, 14, 10, 1, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1, 18, 15, 6, 14, 14, 15, 2, 1]
theorem rowChecked29 : iterateDiff 19 29 [1] = row29 := by
  exact iterateDiff_step_at 19 28 29 [1] row28 row29 (by decide) rowChecked28 (by decide)

def row30 : List ℕ := [1, 9, 14, 18, 5, 12, 15, 8, 3, 5, 18, 17, 1, 0, 0, 0, 0, 0, 0, 18, 14, 0, 5, 0, 17, 3, 16, 12, 14, 10, 1]
theorem rowChecked30 : iterateDiff 19 30 [1] = row30 := by
  exact iterateDiff_step_at 19 29 30 [1] row29 row30 (by decide) rowChecked29 (by decide)

def row31 : List ℕ := [18, 2, 5, 18, 12, 9, 2, 8, 0, 10, 16, 4, 4, 1, 0, 0, 0, 0, 0, 1, 9, 14, 18, 5, 12, 15, 8, 3, 5, 18, 17, 1]
theorem rowChecked31 : iterateDiff 19 31 [1] = row31 := by
  exact iterateDiff_step_at 19 30 31 [1] row30 row31 (by decide) rowChecked30 (by decide)

def row32 : List ℕ := [1, 14, 6, 9, 15, 15, 14, 14, 8, 14, 5, 6, 9, 9, 1, 0, 0, 0, 0, 18, 2, 5, 18, 12, 9, 2, 8, 0, 10, 16, 4, 4, 1]
theorem rowChecked32 : iterateDiff 19 32 [1] = row32 := by
  exact iterateDiff_step_at 19 31 32 [1] row31 row32 (by decide) rowChecked31 (by decide)

def row33 : List ℕ := [18, 11, 15, 8, 10, 1, 12, 16, 18, 1, 16, 9, 3, 16, 13, 1, 0, 0, 0, 1, 14, 6, 9, 15, 15, 14, 14, 8, 14, 5, 6, 9, 9, 1]
theorem rowChecked33 : iterateDiff 19 33 [1] = row33 := by
  exact iterateDiff_step_at 19 32 33 [1] row32 row33 (by decide) rowChecked32 (by decide)

def row34 : List ℕ := [1, 15, 4, 2, 15, 4, 12, 17, 6, 8, 15, 3, 8, 7, 11, 16, 1, 0, 0, 18, 11, 15, 8, 10, 1, 12, 16, 18, 1, 16, 9, 3, 16, 13, 1]
theorem rowChecked34 : iterateDiff 19 34 [1] = row34 := by
  exact iterateDiff_step_at 19 33 34 [1] row33 row34 (by decide) rowChecked33 (by decide)

end RowsP19
