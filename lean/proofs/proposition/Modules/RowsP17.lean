import DiffList
open ShiftedPascal.Dense
namespace RowsP17
def row0 : List ℕ := [1]
theorem rowChecked0 : iterateDiff 17 0 [1] = row0 := rfl
def row1 : List ℕ := [16, 1]
theorem rowChecked1 : iterateDiff 17 1 [1] = row1 := by
  exact iterateDiff_step_at 17 0 1 [1] row0 row1 (by decide) rowChecked0 (by decide)

def row2 : List ℕ := [1, 14, 1]
theorem rowChecked2 : iterateDiff 17 2 [1] = row2 := by
  exact iterateDiff_step_at 17 1 2 [1] row1 row2 (by decide) rowChecked1 (by decide)

def row3 : List ℕ := [16, 7, 11, 1]
theorem rowChecked3 : iterateDiff 17 3 [1] = row3 := by
  exact iterateDiff_step_at 17 2 3 [1] row2 row3 (by decide) rowChecked2 (by decide)

def row4 : List ℕ := [1, 2, 8, 7, 1]
theorem rowChecked4 : iterateDiff 17 4 [1] = row4 := by
  exact iterateDiff_step_at 17 3 4 [1] row3 row4 (by decide) rowChecked3 (by decide)

def row5 : List ℕ := [16, 14, 12, 14, 2, 1]
theorem rowChecked5 : iterateDiff 17 5 [1] = row5 := by
  exact iterateDiff_step_at 17 4 5 [1] row4 row5 (by decide) rowChecked4 (by decide)

def row6 : List ℕ := [1, 5, 12, 7, 4, 13, 1]
theorem rowChecked6 : iterateDiff 17 6 [1] = row6 := by
  exact iterateDiff_step_at 17 5 6 [1] row5 row6 (by decide) rowChecked5 (by decide)

def row7 : List ℕ := [16, 8, 3, 1, 4, 11, 6, 1]
theorem rowChecked7 : iterateDiff 17 7 [1] = row7 := by
  exact iterateDiff_step_at 17 6 7 [1] row6 row7 (by decide) rowChecked6 (by decide)

def row8 : List ℕ := [1, 0, 16, 16, 15, 6, 3, 15, 1]
theorem rowChecked8 : iterateDiff 17 8 [1] = row8 := by
  exact iterateDiff_step_at 17 7 8 [1] row7 row8 (by decide) rowChecked7 (by decide)

def row9 : List ℕ := [16, 1, 3, 3, 9, 13, 2, 2, 6, 1]
theorem rowChecked9 : iterateDiff 17 9 [1] = row9 := by
  exact iterateDiff_step_at 17 8 9 [1] row8 row9 (by decide) rowChecked8 (by decide)

def row10 : List ℕ := [1, 14, 9, 8, 9, 16, 16, 3, 16, 13, 1]
theorem rowChecked10 : iterateDiff 17 10 [1] = row10 := by
  exact iterateDiff_step_at 17 9 10 [1] row9 row10 (by decide) rowChecked9 (by decide)

def row11 : List ℕ := [16, 7, 4, 11, 14, 15, 6, 9, 12, 5, 2, 1]
theorem rowChecked11 : iterateDiff 17 11 [1] = row11 := by
  exact iterateDiff_step_at 17 10 11 [1] row10 row11 (by decide) rowChecked10 (by decide)

def row12 : List ℕ := [1, 2, 12, 11, 9, 9, 7, 2, 3, 13, 0, 7, 1]
theorem rowChecked12 : iterateDiff 17 12 [1] = row12 := by
  exact iterateDiff_step_at 17 11 12 [1] row11 row12 (by decide) rowChecked11 (by decide)

def row13 : List ℕ := [16, 14, 0, 2, 0, 6, 11, 8, 9, 9, 13, 1, 11, 1]
theorem rowChecked13 : iterateDiff 17 13 [1] = row13 := by
  exact iterateDiff_step_at 17 12 13 [1] row12 row13 (by decide) rowChecked12 (by decide)

def row14 : List ℕ := [1, 5, 14, 9, 2, 15, 14, 15, 12, 4, 2, 1, 11, 14, 1]
theorem rowChecked14 : iterateDiff 17 14 [1] = row14 := by
  exact iterateDiff_step_at 17 13 14 [1] row13 row14 (by decide) rowChecked13 (by decide)

def row15 : List ℕ := [16, 8, 14, 12, 16, 14, 2, 13, 9, 6, 16, 7, 11, 2, 16, 1]
theorem rowChecked15 : iterateDiff 17 15 [1] = row15 := by
  exact iterateDiff_step_at 17 14 15 [1] row14 row15 (by decide) rowChecked14 (by decide)

def row16 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked16 : iterateDiff 17 16 [1] = row16 := by
  exact iterateDiff_step_at 17 15 16 [1] row15 row16 (by decide) rowChecked15 (by decide)

def row17 : List ℕ := [16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked17 : iterateDiff 17 17 [1] = row17 := by
  exact iterateDiff_step_at 17 16 17 [1] row16 row17 (by decide) rowChecked16 (by decide)

def row18 : List ℕ := [1, 14, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 1]
theorem rowChecked18 : iterateDiff 17 18 [1] = row18 := by
  exact iterateDiff_step_at 17 17 18 [1] row17 row18 (by decide) rowChecked17 (by decide)

def row19 : List ℕ := [16, 7, 11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 1]
theorem rowChecked19 : iterateDiff 17 19 [1] = row19 := by
  exact iterateDiff_step_at 17 18 19 [1] row18 row19 (by decide) rowChecked18 (by decide)

def row20 : List ℕ := [1, 2, 8, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 11, 1]
theorem rowChecked20 : iterateDiff 17 20 [1] = row20 := by
  exact iterateDiff_step_at 17 19 20 [1] row19 row20 (by decide) rowChecked19 (by decide)

def row21 : List ℕ := [16, 14, 12, 14, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 8, 7, 1]
theorem rowChecked21 : iterateDiff 17 21 [1] = row21 := by
  exact iterateDiff_step_at 17 20 21 [1] row20 row21 (by decide) rowChecked20 (by decide)

def row22 : List ℕ := [1, 5, 12, 7, 4, 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 14, 12, 14, 2, 1]
theorem rowChecked22 : iterateDiff 17 22 [1] = row22 := by
  exact iterateDiff_step_at 17 21 22 [1] row21 row22 (by decide) rowChecked21 (by decide)

def row23 : List ℕ := [16, 8, 3, 1, 4, 11, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 12, 7, 4, 13, 1]
theorem rowChecked23 : iterateDiff 17 23 [1] = row23 := by
  exact iterateDiff_step_at 17 22 23 [1] row22 row23 (by decide) rowChecked22 (by decide)

def row24 : List ℕ := [1, 0, 16, 16, 15, 6, 3, 15, 1, 0, 0, 0, 0, 0, 0, 0, 0, 16, 8, 3, 1, 4, 11, 6, 1]
theorem rowChecked24 : iterateDiff 17 24 [1] = row24 := by
  exact iterateDiff_step_at 17 23 24 [1] row23 row24 (by decide) rowChecked23 (by decide)

def row25 : List ℕ := [16, 1, 3, 3, 9, 13, 2, 2, 6, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 16, 16, 15, 6, 3, 15, 1]
theorem rowChecked25 : iterateDiff 17 25 [1] = row25 := by
  exact iterateDiff_step_at 17 24 25 [1] row24 row25 (by decide) rowChecked24 (by decide)

def row26 : List ℕ := [1, 14, 9, 8, 9, 16, 16, 3, 16, 13, 1, 0, 0, 0, 0, 0, 0, 16, 1, 3, 3, 9, 13, 2, 2, 6, 1]
theorem rowChecked26 : iterateDiff 17 26 [1] = row26 := by
  exact iterateDiff_step_at 17 25 26 [1] row25 row26 (by decide) rowChecked25 (by decide)

def row27 : List ℕ := [16, 7, 4, 11, 14, 15, 6, 9, 12, 5, 2, 1, 0, 0, 0, 0, 0, 1, 14, 9, 8, 9, 16, 16, 3, 16, 13, 1]
theorem rowChecked27 : iterateDiff 17 27 [1] = row27 := by
  exact iterateDiff_step_at 17 26 27 [1] row26 row27 (by decide) rowChecked26 (by decide)

def row28 : List ℕ := [1, 2, 12, 11, 9, 9, 7, 2, 3, 13, 0, 7, 1, 0, 0, 0, 0, 16, 7, 4, 11, 14, 15, 6, 9, 12, 5, 2, 1]
theorem rowChecked28 : iterateDiff 17 28 [1] = row28 := by
  exact iterateDiff_step_at 17 27 28 [1] row27 row28 (by decide) rowChecked27 (by decide)

def row29 : List ℕ := [16, 14, 0, 2, 0, 6, 11, 8, 9, 9, 13, 1, 11, 1, 0, 0, 0, 1, 2, 12, 11, 9, 9, 7, 2, 3, 13, 0, 7, 1]
theorem rowChecked29 : iterateDiff 17 29 [1] = row29 := by
  exact iterateDiff_step_at 17 28 29 [1] row28 row29 (by decide) rowChecked28 (by decide)

def row30 : List ℕ := [1, 5, 14, 9, 2, 15, 14, 15, 12, 4, 2, 1, 11, 14, 1, 0, 0, 16, 14, 0, 2, 0, 6, 11, 8, 9, 9, 13, 1, 11, 1]
theorem rowChecked30 : iterateDiff 17 30 [1] = row30 := by
  exact iterateDiff_step_at 17 29 30 [1] row29 row30 (by decide) rowChecked29 (by decide)

def row31 : List ℕ := [16, 8, 14, 12, 16, 14, 2, 13, 9, 6, 16, 7, 11, 2, 16, 1, 0, 1, 5, 14, 9, 2, 15, 14, 15, 12, 4, 2, 1, 11, 14, 1]
theorem rowChecked31 : iterateDiff 17 31 [1] = row31 := by
  exact iterateDiff_step_at 17 30 31 [1] row30 row31 (by decide) rowChecked30 (by decide)

def row32 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16, 8, 14, 12, 16, 14, 2, 13, 9, 6, 16, 7, 11, 2, 16, 1]
theorem rowChecked32 : iterateDiff 17 32 [1] = row32 := by
  exact iterateDiff_step_at 17 31 32 [1] row31 row32 (by decide) rowChecked31 (by decide)

def row33 : List ℕ := [16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked33 : iterateDiff 17 33 [1] = row33 := by
  exact iterateDiff_step_at 17 32 33 [1] row32 row33 (by decide) rowChecked32 (by decide)

def row34 : List ℕ := [1, 14, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked34 : iterateDiff 17 34 [1] = row34 := by
  exact iterateDiff_step_at 17 33 34 [1] row33 row34 (by decide) rowChecked33 (by decide)

def row35 : List ℕ := [16, 7, 11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 11, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 1]
theorem rowChecked35 : iterateDiff 17 35 [1] = row35 := by
  exact iterateDiff_step_at 17 34 35 [1] row34 row35 (by decide) rowChecked34 (by decide)

def row36 : List ℕ := [1, 2, 8, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 14, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 1]
theorem rowChecked36 : iterateDiff 17 36 [1] = row36 := by
  exact iterateDiff_step_at 17 35 36 [1] row35 row36 (by decide) rowChecked35 (by decide)

def row37 : List ℕ := [16, 14, 12, 14, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 16, 14, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 11, 1]
theorem rowChecked37 : iterateDiff 17 37 [1] = row37 := by
  exact iterateDiff_step_at 17 36 37 [1] row36 row37 (by decide) rowChecked36 (by decide)

def row38 : List ℕ := [1, 5, 12, 7, 4, 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 7, 11, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 8, 7, 1]
theorem rowChecked38 : iterateDiff 17 38 [1] = row38 := by
  exact iterateDiff_step_at 17 37 38 [1] row37 row38 (by decide) rowChecked37 (by decide)

def row39 : List ℕ := [16, 8, 3, 1, 4, 11, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 10, 7, 14, 8, 9, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 14, 12, 14, 2, 1]
theorem rowChecked39 : iterateDiff 17 39 [1] = row39 := by
  exact iterateDiff_step_at 17 38 39 [1] row38 row39 (by decide) rowChecked38 (by decide)

def row40 : List ℕ := [1, 0, 16, 16, 15, 6, 3, 15, 1, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 6, 2, 8, 5, 12, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 12, 7, 4, 13, 1]
theorem rowChecked40 : iterateDiff 17 40 [1] = row40 := by
  exact iterateDiff_step_at 17 39 40 [1] row39 row40 (by decide) rowChecked39 (by decide)

def row41 : List ℕ := [16, 1, 3, 3, 9, 13, 2, 2, 6, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 15, 15, 13, 12, 6, 13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 16, 8, 3, 1, 4, 11, 6, 1]
theorem rowChecked41 : iterateDiff 17 41 [1] = row41 := by
  exact iterateDiff_step_at 17 40 41 [1] row40 row41 (by decide) rowChecked40 (by decide)

def row42 : List ℕ := [1, 14, 9, 8, 9, 16, 16, 3, 16, 13, 1, 0, 0, 0, 0, 0, 0, 15, 2, 6, 6, 1, 9, 4, 4, 12, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 16, 16, 15, 6, 3, 15, 1]
theorem rowChecked42 : iterateDiff 17 42 [1] = row42 := by
  exact iterateDiff_step_at 17 41 42 [1] row41 row42 (by decide) rowChecked41 (by decide)

def row43 : List ℕ := [16, 7, 4, 11, 14, 15, 6, 9, 12, 5, 2, 1, 0, 0, 0, 0, 0, 2, 11, 1, 16, 1, 15, 15, 6, 15, 9, 2, 0, 0, 0, 0, 0, 0, 16, 1, 3, 3, 9, 13, 2, 2, 6, 1]
theorem rowChecked43 : iterateDiff 17 43 [1] = row43 := by
  exact iterateDiff_step_at 17 42 43 [1] row42 row43 (by decide) rowChecked42 (by decide)

def row44 : List ℕ := [1, 2, 12, 11, 9, 9, 7, 2, 3, 13, 0, 7, 1, 0, 0, 0, 0, 15, 14, 8, 5, 11, 13, 12, 1, 7, 10, 4, 2, 0, 0, 0, 0, 0, 1, 14, 9, 8, 9, 16, 16, 3, 16, 13, 1]
theorem rowChecked44 : iterateDiff 17 44 [1] = row44 := by
  exact iterateDiff_step_at 17 43 44 [1] row43 row44 (by decide) rowChecked43 (by decide)

def row45 : List ℕ := [16, 14, 0, 2, 0, 6, 11, 8, 9, 9, 13, 1, 11, 1, 0, 0, 0, 2, 4, 7, 5, 1, 1, 14, 4, 6, 9, 0, 14, 2, 0, 0, 0, 0, 16, 7, 4, 11, 14, 15, 6, 9, 12, 5, 2, 1]
theorem rowChecked45 : iterateDiff 17 45 [1] = row45 := by
  exact iterateDiff_step_at 17 44 45 [1] row44 row45 (by decide) rowChecked44 (by decide)

def row46 : List ℕ := [1, 5, 14, 9, 2, 15, 14, 15, 12, 4, 2, 1, 11, 14, 1, 0, 0, 15, 11, 0, 4, 0, 12, 5, 16, 1, 1, 9, 2, 5, 2, 0, 0, 0, 1, 2, 12, 11, 9, 9, 7, 2, 3, 13, 0, 7, 1]
theorem rowChecked46 : iterateDiff 17 46 [1] = row46 := by
  exact iterateDiff_step_at 17 45 46 [1] row45 row46 (by decide) rowChecked45 (by decide)

def row47 : List ℕ := [16, 8, 14, 12, 16, 14, 2, 13, 9, 6, 16, 7, 11, 2, 16, 1, 0, 2, 10, 11, 1, 4, 13, 11, 13, 7, 8, 4, 2, 5, 11, 2, 0, 0, 16, 14, 0, 2, 0, 6, 11, 8, 9, 9, 13, 1, 11, 1]
theorem rowChecked47 : iterateDiff 17 47 [1] = row47 := by
  exact iterateDiff_step_at 17 46 47 [1] row46 row47 (by decide) rowChecked46 (by decide)

def row48 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 15, 16, 11, 7, 15, 11, 4, 9, 1, 12, 15, 14, 5, 4, 15, 2, 0, 1, 5, 14, 9, 2, 15, 14, 15, 12, 4, 2, 1, 11, 14, 1]
theorem rowChecked48 : iterateDiff 17 48 [1] = row48 := by
  exact iterateDiff_step_at 17 47 48 [1] row47 row48 (by decide) rowChecked47 (by decide)

def row49 : List ℕ := [16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16, 8, 14, 12, 16, 14, 2, 13, 9, 6, 16, 7, 11, 2, 16, 1]
theorem rowChecked49 : iterateDiff 17 49 [1] = row49 := by
  exact iterateDiff_step_at 17 48 49 [1] row48 row49 (by decide) rowChecked48 (by decide)

def row50 : List ℕ := [1, 14, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked50 : iterateDiff 17 50 [1] = row50 := by
  exact iterateDiff_step_at 17 49 50 [1] row49 row50 (by decide) rowChecked49 (by decide)

def row51 : List ℕ := [16, 7, 11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked51 : iterateDiff 17 51 [1] = row51 := by
  exact iterateDiff_step_at 17 50 51 [1] row50 row51 (by decide) rowChecked50 (by decide)

def row52 : List ℕ := [1, 2, 8, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 4, 16, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 1]
theorem rowChecked52 : iterateDiff 17 52 [1] = row52 := by
  exact iterateDiff_step_at 17 51 52 [1] row51 row52 (by decide) rowChecked51 (by decide)

def row53 : List ℕ := [16, 14, 12, 14, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 7, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 4, 16, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 1]
theorem rowChecked53 : iterateDiff 17 53 [1] = row53 := by
  exact iterateDiff_step_at 17 52 53 [1] row52 row53 (by decide) rowChecked52 (by decide)

def row54 : List ℕ := [1, 5, 12, 7, 4, 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8, 2, 8, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 7, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 11, 1]
theorem rowChecked54 : iterateDiff 17 54 [1] = row54 := by
  exact iterateDiff_step_at 17 53 54 [1] row53 row54 (by decide) rowChecked53 (by decide)

def row55 : List ℕ := [16, 8, 3, 1, 4, 11, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 15, 2, 4, 12, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8, 2, 8, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 8, 7, 1]
theorem rowChecked55 : iterateDiff 17 55 [1] = row55 := by
  exact iterateDiff_step_at 17 54 55 [1] row54 row55 (by decide) rowChecked54 (by decide)

end RowsP17
