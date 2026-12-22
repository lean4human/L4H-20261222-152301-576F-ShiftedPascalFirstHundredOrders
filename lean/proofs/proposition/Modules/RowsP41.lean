import DiffList
open ShiftedPascal.Dense
namespace RowsP41
def row0 : List ℕ := [1]
theorem rowChecked0 : iterateDiff 41 0 [1] = row0 := rfl
def row1 : List ℕ := [40, 1]
theorem rowChecked1 : iterateDiff 41 1 [1] = row1 := by
  exact iterateDiff_step_at 41 0 1 [1] row0 row1 (by decide) rowChecked0 (by decide)

def row2 : List ℕ := [1, 38, 1]
theorem rowChecked2 : iterateDiff 41 2 [1] = row2 := by
  exact iterateDiff_step_at 41 1 2 [1] row1 row2 (by decide) rowChecked1 (by decide)

def row3 : List ℕ := [40, 7, 35, 1]
theorem rowChecked3 : iterateDiff 41 3 [1] = row3 := by
  exact iterateDiff_step_at 41 2 3 [1] row2 row3 (by decide) rowChecked2 (by decide)

def row4 : List ℕ := [1, 26, 25, 31, 1]
theorem rowChecked4 : iterateDiff 41 4 [1] = row4 := by
  exact iterateDiff_step_at 41 3 4 [1] row3 row4 (by decide) rowChecked3 (by decide)

def row5 : List ℕ := [40, 31, 33, 24, 26, 1]
theorem rowChecked5 : iterateDiff 41 5 [1] = row5 := by
  exact iterateDiff_step_at 41 4 5 [1] row4 row5 (by decide) rowChecked4 (by decide)

def row6 : List ℕ := [1, 19, 14, 19, 17, 20, 1]
theorem rowChecked6 : iterateDiff 41 6 [1] = row6 := by
  exact iterateDiff_step_at 41 5 6 [1] row5 row6 (by decide) rowChecked5 (by decide)

def row7 : List ℕ := [40, 4, 18, 20, 16, 20, 13, 1]
theorem rowChecked7 : iterateDiff 41 7 [1] = row7 := by
  exact iterateDiff_step_at 41 6 7 [1] row6 row7 (by decide) rowChecked6 (by decide)

def row8 : List ℕ := [1, 32, 32, 20, 22, 19, 11, 5, 1]
theorem rowChecked8 : iterateDiff 41 8 [1] = row8 := by
  exact iterateDiff_step_at 41 7 8 [1] row7 row8 (by decide) rowChecked7 (by decide)

def row9 : List ℕ := [40, 19, 18, 34, 33, 31, 24, 12, 37, 1]
theorem rowChecked9 : iterateDiff 41 9 [1] = row9 := by
  exact iterateDiff_step_at 41 8 9 [1] row8 row9 (by decide) rowChecked8 (by decide)

def row10 : List ℕ := [1, 2, 6, 5, 33, 11, 27, 10, 7, 27, 1]
theorem rowChecked10 : iterateDiff 41 10 [1] = row10 := by
  exact iterateDiff_step_at 41 9 10 [1] row9 row10 (by decide) rowChecked9 (by decide)

def row11 : List ℕ := [40, 38, 25, 27, 4, 8, 27, 29, 29, 24, 16, 1]
theorem rowChecked11 : iterateDiff 41 11 [1] = row11 := by
  exact iterateDiff_step_at 41 10 11 [1] row10 row11 (by decide) rowChecked10 (by decide)

def row12 : List ℕ := [1, 5, 4, 40, 7, 38, 24, 0, 14, 35, 12, 4, 1]
theorem rowChecked12 : iterateDiff 41 12 [1] = row12 := by
  exact iterateDiff_step_at 41 11 12 [1] row11 row12 (by decide) rowChecked11 (by decide)

def row13 : List ℕ := [40, 32, 34, 8, 5, 25, 34, 24, 38, 33, 26, 5, 32, 1]
theorem rowChecked13 : iterateDiff 41 13 [1] = row13 := by
  exact iterateDiff_step_at 41 12 13 [1] row12 row13 (by decide) rowChecked12 (by decide)

def row14 : List ℕ := [1, 17, 12, 2, 24, 19, 33, 6, 10, 36, 34, 7, 40, 18, 1]
theorem rowChecked14 : iterateDiff 41 14 [1] = row14 := by
  exact iterateDiff_step_at 41 13 14 [1] row13 row14 (by decide) rowChecked13 (by decide)

def row15 : List ℕ := [40, 8, 22, 4, 5, 33, 34, 26, 39, 19, 31, 32, 20, 34, 3, 1]
theorem rowChecked15 : iterateDiff 41 15 [1] = row15 := by
  exact iterateDiff_step_at 41 14 15 [1] row14 row15 (by decide) rowChecked14 (by decide)

def row16 : List ℕ := [1, 24, 24, 6, 20, 12, 0, 31, 3, 13, 6, 16, 18, 36, 30, 28, 1]
theorem rowChecked16 : iterateDiff 41 16 [1] = row16 := by
  exact iterateDiff_step_at 41 15 16 [1] row15 row16 (by decide) rowChecked15 (by decide)

def row17 : List ℕ := [40, 35, 34, 0, 29, 30, 12, 39, 4, 37, 29, 19, 28, 6, 37, 33, 11, 1]
theorem rowChecked17 : iterateDiff 41 17 [1] = row17 := by
  exact iterateDiff_step_at 41 16 17 [1] row16 row17 (by decide) rowChecked16 (by decide)

def row18 : List ℕ := [1, 11, 15, 34, 19, 13, 28, 28, 3, 3, 5, 6, 24, 26, 25, 1, 10, 34, 1]
theorem rowChecked18 : iterateDiff 41 18 [1] = row18 := by
  exact iterateDiff_step_at 41 17 18 [1] row17 row18 (by decide) rowChecked17 (by decide)

def row19 : List ℕ := [40, 20, 7, 2, 21, 23, 22, 9, 1, 14, 30, 15, 22, 29, 20, 9, 36, 13, 15, 1]
theorem rowChecked19 : iterateDiff 41 19 [1] = row19 := by
  exact iterateDiff_step_at 41 18 19 [1] row18 row19 (by decide) rowChecked18 (by decide)

def row20 : List ℕ := [1, 0, 40, 40, 20, 6, 33, 32, 0, 25, 12, 14, 16, 26, 16, 40, 12, 7, 15, 36, 1]
theorem rowChecked20 : iterateDiff 41 20 [1] = row20 := by
  exact iterateDiff_step_at 41 19 20 [1] row19 row20 (by decide) rowChecked19 (by decide)

def row21 : List ℕ := [40, 1, 3, 3, 22, 25, 21, 23, 32, 37, 16, 8, 11, 21, 32, 32, 0, 9, 9, 33, 15, 1]
theorem rowChecked21 : iterateDiff 41 21 [1] = row21 := by
  exact iterateDiff_step_at 41 20 21 [1] row20 row21 (by decide) rowChecked20 (by decide)

def row22 : List ℕ := [1, 38, 33, 32, 16, 36, 1, 1, 22, 31, 25, 2, 29, 4, 33, 12, 32, 2, 2, 5, 5, 34, 1]
theorem rowChecked22 : iterateDiff 41 22 [1] = row22 := by
  exact iterateDiff_step_at 41 21 22 [1] row21 row22 (by decide) rowChecked21 (by decide)

def row23 : List ℕ := [40, 7, 21, 28, 34, 5, 29, 34, 8, 40, 2, 1, 35, 14, 1, 5, 1, 37, 5, 25, 23, 36, 11, 1]
theorem rowChecked23 : iterateDiff 41 23 [1] = row23 := by
  exact iterateDiff_step_at 41 22 23 [1] row22 row23 (by decide) rowChecked22 (by decide)

def row24 : List ℕ := [1, 26, 26, 32, 22, 4, 7, 3, 3, 18, 18, 31, 38, 3, 40, 3, 29, 32, 24, 38, 34, 10, 29, 28, 1]
theorem rowChecked24 : iterateDiff 41 24 [1] = row24 := by
  exact iterateDiff_step_at 41 23 24 [1] row23 row24 (by decide) rowChecked23 (by decide)

def row25 : List ℕ := [40, 31, 30, 21, 4, 39, 37, 24, 17, 28, 25, 15, 29, 37, 18, 33, 2, 27, 27, 2, 21, 19, 40, 13, 3, 1]
theorem rowChecked25 : iterateDiff 41 25 [1] = row25 := by
  exact iterateDiff_step_at 41 24 25 [1] row24 row25 (by decide) rowChecked24 (by decide)

def row26 : List ℕ := [1, 19, 23, 28, 1, 16, 26, 9, 35, 24, 40, 9, 7, 3, 13, 23, 40, 8, 6, 28, 12, 13, 1, 15, 20, 18, 1]
theorem rowChecked26 : iterateDiff 41 26 [1] = row26 := by
  exact iterateDiff_step_at 41 25 26 [1] row25 row26 (by decide) rowChecked25 (by decide)

def row27 : List ℕ := [40, 4, 32, 34, 23, 28, 39, 36, 22, 0, 35, 14, 0, 6, 13, 14, 40, 19, 17, 20, 22, 13, 31, 10, 7, 3, 32, 1]
theorem rowChecked27 : iterateDiff 41 27 [1] = row27 := by
  exact iterateDiff_step_at 41 26 27 [1] row26 row27 (by decide) rowChecked26 (by decide)

def row28 : List ℕ := [1, 32, 31, 19, 1, 19, 1, 38, 2, 22, 25, 31, 14, 39, 16, 35, 31, 26, 24, 27, 9, 23, 38, 37, 40, 11, 0, 4, 1]
theorem rowChecked28 : iterateDiff 41 28 [1] = row28 := by
  exact iterateDiff_step_at 41 27 28 [1] row27 row28 (by decide) rowChecked27 (by decide)

def row29 : List ℕ := [40, 19, 21, 37, 14, 10, 12, 25, 20, 28, 34, 22, 13, 1, 4, 30, 0, 14, 21, 17, 2, 36, 10, 11, 21, 0, 11, 11, 16, 1]
theorem rowChecked29 : iterateDiff 41 29 [1] = row29 := by
  exact iterateDiff_step_at 41 28 29 [1] row28 row29 (by decide) rowChecked28 (by decide)

def row30 : List ℕ := [1, 2, 38, 37, 8, 36, 8, 17, 9, 27, 23, 16, 17, 40, 23, 16, 30, 35, 25, 9, 16, 30, 11, 33, 19, 21, 31, 31, 39, 27, 1]
theorem rowChecked30 : iterateDiff 41 30 [1] = row30 := by
  exact iterateDiff_step_at 41 29 30 [1] row29 row30 (by decide) rowChecked29 (by decide)

def row31 : List ℕ := [40, 38, 11, 13, 38, 38, 21, 36, 18, 26, 20, 36, 0, 31, 23, 13, 39, 15, 11, 9, 1, 12, 23, 39, 9, 6, 4, 24, 7, 8, 37, 1]
theorem rowChecked31 : iterateDiff 41 31 [1] = row31 := by
  exact iterateDiff_step_at 41 30 31 [1] row30 row31 (by decide) rowChecked30 (by decide)

def row32 : List ℕ := [1, 5, 5, 0, 28, 15, 14, 20, 38, 4, 11, 39, 36, 17, 14, 20, 6, 15, 11, 36, 29, 24, 16, 30, 19, 17, 21, 29, 26, 13, 9, 5, 1]
theorem rowChecked32 : iterateDiff 41 32 [1] = row32 := by
  exact iterateDiff_step_at 41 31 32 [1] row31 row32 (by decide) rowChecked31 (by decide)

def row33 : List ℕ := [40, 32, 31, 5, 24, 20, 40, 18, 6, 39, 6, 35, 22, 3, 12, 22, 0, 23, 11, 29, 1, 34, 25, 34, 6, 28, 24, 29, 13, 5, 21, 13, 13, 1]
theorem rowChecked33 : iterateDiff 41 33 [1] = row33 := by
  exact iterateDiff_step_at 41 32 33 [1] row32 row33 (by decide) rowChecked32 (by decide)

def row34 : List ℕ := [1, 17, 21, 11, 8, 27, 27, 19, 5, 26, 14, 37, 36, 21, 28, 29, 22, 37, 19, 5, 8, 32, 33, 29, 7, 16, 36, 32, 21, 27, 10, 15, 35, 20, 1]
theorem rowChecked34 : iterateDiff 41 34 [1] = row34 := by
  exact iterateDiff_step_at 41 33 34 [1] row33 row34 (by decide) rowChecked33 (by decide)

def row35 : List ℕ := [40, 8, 36, 18, 12, 10, 2, 39, 15, 32, 36, 21, 20, 29, 11, 15, 24, 12, 4, 1, 1, 1, 11, 34, 18, 1, 28, 1, 38, 31, 4, 22, 8, 11, 26, 1]
theorem rowChecked35 : iterateDiff 41 35 [1] = row35 := by
  exact iterateDiff_step_at 41 34 35 [1] row34 row35 (by decide) rowChecked34 (by decide)

def row36 : List ℕ := [1, 24, 23, 5, 40, 34, 37, 18, 27, 23, 5, 30, 7, 24, 28, 17, 17, 13, 18, 25, 21, 20, 35, 15, 35, 33, 24, 0, 6, 10, 30, 38, 4, 3, 3, 31, 1]
theorem rowChecked36 : iterateDiff 41 36 [1] = row36 := by
  exact iterateDiff_step_at 41 35 36 [1] row35 row36 (by decide) rowChecked35 (by decide)

def row37 : List ℕ := [40, 35, 37, 3, 10, 0, 21, 16, 21, 2, 9, 14, 21, 40, 14, 2, 15, 29, 40, 10, 35, 32, 35, 3, 1, 38, 0, 24, 31, 34, 23, 3, 29, 25, 21, 35, 35, 1]
theorem rowChecked37 : iterateDiff 41 37 [1] = row37 := by
  exact iterateDiff_step_at 41 36 37 [1] row36 row37 (by decide) rowChecked36 (by decide)

def row38 : List ℕ := [1, 11, 6, 25, 35, 10, 17, 16, 32, 1, 26, 5, 28, 35, 35, 23, 34, 26, 7, 4, 13, 28, 6, 4, 19, 38, 38, 25, 27, 36, 18, 9, 30, 40, 28, 32, 11, 38, 1]
theorem rowChecked38 : iterateDiff 41 38 [1] = row38 := by
  exact iterateDiff_step_at 41 37 38 [1] row37 row38 (by decide) rowChecked37 (by decide)

def row39 : List ℕ := [40, 20, 34, 29, 14, 16, 14, 12, 15, 22, 2, 7, 10, 30, 2, 36, 19, 17, 16, 9, 18, 12, 13, 33, 21, 15, 37, 35, 21, 13, 11, 17, 3, 23, 3, 24, 35, 2, 40, 1]
theorem rowChecked39 : iterateDiff 41 39 [1] = row39 := by
  exact iterateDiff_step_at 41 38 39 [1] row38 row39 (by decide) rowChecked38 (by decide)

def row40 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked40 : iterateDiff 41 40 [1] = row40 := by
  exact iterateDiff_step_at 41 39 40 [1] row39 row40 (by decide) rowChecked39 (by decide)

def row41 : List ℕ := [40, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked41 : iterateDiff 41 41 [1] = row41 := by
  exact iterateDiff_step_at 41 40 41 [1] row40 row41 (by decide) rowChecked40 (by decide)

def row42 : List ℕ := [1, 38, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 1]
theorem rowChecked42 : iterateDiff 41 42 [1] = row42 := by
  exact iterateDiff_step_at 41 41 42 [1] row41 row42 (by decide) rowChecked41 (by decide)

def row43 : List ℕ := [40, 7, 35, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 38, 1]
theorem rowChecked43 : iterateDiff 41 43 [1] = row43 := by
  exact iterateDiff_step_at 41 42 43 [1] row42 row43 (by decide) rowChecked42 (by decide)

def row44 : List ℕ := [1, 26, 25, 31, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 7, 35, 1]
theorem rowChecked44 : iterateDiff 41 44 [1] = row44 := by
  exact iterateDiff_step_at 41 43 44 [1] row43 row44 (by decide) rowChecked43 (by decide)

def row45 : List ℕ := [40, 31, 33, 24, 26, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 26, 25, 31, 1]
theorem rowChecked45 : iterateDiff 41 45 [1] = row45 := by
  exact iterateDiff_step_at 41 44 45 [1] row44 row45 (by decide) rowChecked44 (by decide)

def row46 : List ℕ := [1, 19, 14, 19, 17, 20, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 31, 33, 24, 26, 1]
theorem rowChecked46 : iterateDiff 41 46 [1] = row46 := by
  exact iterateDiff_step_at 41 45 46 [1] row45 row46 (by decide) rowChecked45 (by decide)

def row47 : List ℕ := [40, 4, 18, 20, 16, 20, 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 19, 14, 19, 17, 20, 1]
theorem rowChecked47 : iterateDiff 41 47 [1] = row47 := by
  exact iterateDiff_step_at 41 46 47 [1] row46 row47 (by decide) rowChecked46 (by decide)

def row48 : List ℕ := [1, 32, 32, 20, 22, 19, 11, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 4, 18, 20, 16, 20, 13, 1]
theorem rowChecked48 : iterateDiff 41 48 [1] = row48 := by
  exact iterateDiff_step_at 41 47 48 [1] row47 row48 (by decide) rowChecked47 (by decide)

def row49 : List ℕ := [40, 19, 18, 34, 33, 31, 24, 12, 37, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 32, 32, 20, 22, 19, 11, 5, 1]
theorem rowChecked49 : iterateDiff 41 49 [1] = row49 := by
  exact iterateDiff_step_at 41 48 49 [1] row48 row49 (by decide) rowChecked48 (by decide)

end RowsP41
