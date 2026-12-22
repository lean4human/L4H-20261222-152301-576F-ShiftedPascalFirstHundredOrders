import DiffList
open ShiftedPascal.Dense
namespace RowsP13
def row0 : List ℕ := [1]
theorem rowChecked0 : iterateDiff 13 0 [1] = row0 := rfl
def row1 : List ℕ := [12, 1]
theorem rowChecked1 : iterateDiff 13 1 [1] = row1 := by
  exact iterateDiff_step_at 13 0 1 [1] row0 row1 (by decide) rowChecked0 (by decide)

def row2 : List ℕ := [1, 10, 1]
theorem rowChecked2 : iterateDiff 13 2 [1] = row2 := by
  exact iterateDiff_step_at 13 1 2 [1] row1 row2 (by decide) rowChecked1 (by decide)

def row3 : List ℕ := [12, 7, 7, 1]
theorem rowChecked3 : iterateDiff 13 3 [1] = row3 := by
  exact iterateDiff_step_at 13 2 3 [1] row2 row3 (by decide) rowChecked2 (by decide)

def row4 : List ℕ := [1, 11, 12, 3, 1]
theorem rowChecked4 : iterateDiff 13 4 [1] = row4 := by
  exact iterateDiff_step_at 13 3 4 [1] row3 row4 (by decide) rowChecked3 (by decide)

def row5 : List ℕ := [12, 5, 1, 0, 11, 1]
theorem rowChecked5 : iterateDiff 13 5 [1] = row5 := by
  exact iterateDiff_step_at 13 4 5 [1] row4 row5 (by decide) rowChecked4 (by decide)

def row6 : List ℕ := [1, 2, 2, 1, 10, 5, 1]
theorem rowChecked6 : iterateDiff 13 6 [1] = row6 := by
  exact iterateDiff_step_at 13 5 6 [1] row5 row6 (by decide) rowChecked5 (by decide)

def row7 : List ℕ := [12, 10, 9, 11, 3, 6, 11, 1]
theorem rowChecked7 : iterateDiff 13 7 [1] = row7 := by
  exact iterateDiff_step_at 13 6 7 [1] row6 row7 (by decide) rowChecked6 (by decide)

def row8 : List ℕ := [1, 5, 9, 4, 9, 6, 7, 3, 1]
theorem rowChecked8 : iterateDiff 13 8 [1] = row8 := by
  exact iterateDiff_step_at 13 7 8 [1] row7 row8 (by decide) rowChecked7 (by decide)

def row9 : List ℕ := [12, 4, 4, 6, 11, 12, 9, 9, 7, 1]
theorem rowChecked9 : iterateDiff 13 9 [1] = row9 := by
  exact iterateDiff_step_at 13 8 9 [1] row8 row9 (by decide) rowChecked8 (by decide)

def row10 : List ℕ := [1, 4, 5, 6, 3, 4, 1, 2, 11, 10, 1]
theorem rowChecked10 : iterateDiff 13 10 [1] = row10 := by
  exact iterateDiff_step_at 13 9 10 [1] row9 row10 (by decide) rowChecked9 (by decide)

def row11 : List ℕ := [12, 6, 2, 7, 4, 5, 10, 11, 7, 2, 12, 1]
theorem rowChecked11 : iterateDiff 13 11 [1] = row11 := by
  exact iterateDiff_step_at 13 10 11 [1] row10 row11 (by decide) rowChecked10 (by decide)

def row12 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked12 : iterateDiff 13 12 [1] = row12 := by
  exact iterateDiff_step_at 13 11 12 [1] row11 row12 (by decide) rowChecked11 (by decide)

def row13 : List ℕ := [12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked13 : iterateDiff 13 13 [1] = row13 := by
  exact iterateDiff_step_at 13 12 13 [1] row12 row13 (by decide) rowChecked12 (by decide)

def row14 : List ℕ := [1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1]
theorem rowChecked14 : iterateDiff 13 14 [1] = row14 := by
  exact iterateDiff_step_at 13 13 14 [1] row13 row14 (by decide) rowChecked13 (by decide)

def row15 : List ℕ := [12, 7, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 1]
theorem rowChecked15 : iterateDiff 13 15 [1] = row15 := by
  exact iterateDiff_step_at 13 14 15 [1] row14 row15 (by decide) rowChecked14 (by decide)

def row16 : List ℕ := [1, 11, 12, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 12, 7, 7, 1]
theorem rowChecked16 : iterateDiff 13 16 [1] = row16 := by
  exact iterateDiff_step_at 13 15 16 [1] row15 row16 (by decide) rowChecked15 (by decide)

def row17 : List ℕ := [12, 5, 1, 0, 11, 1, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 3, 1]
theorem rowChecked17 : iterateDiff 13 17 [1] = row17 := by
  exact iterateDiff_step_at 13 16 17 [1] row16 row17 (by decide) rowChecked16 (by decide)

def row18 : List ℕ := [1, 2, 2, 1, 10, 5, 1, 0, 0, 0, 0, 0, 0, 12, 5, 1, 0, 11, 1]
theorem rowChecked18 : iterateDiff 13 18 [1] = row18 := by
  exact iterateDiff_step_at 13 17 18 [1] row17 row18 (by decide) rowChecked17 (by decide)

def row19 : List ℕ := [12, 10, 9, 11, 3, 6, 11, 1, 0, 0, 0, 0, 0, 1, 2, 2, 1, 10, 5, 1]
theorem rowChecked19 : iterateDiff 13 19 [1] = row19 := by
  exact iterateDiff_step_at 13 18 19 [1] row18 row19 (by decide) rowChecked18 (by decide)

def row20 : List ℕ := [1, 5, 9, 4, 9, 6, 7, 3, 1, 0, 0, 0, 0, 12, 10, 9, 11, 3, 6, 11, 1]
theorem rowChecked20 : iterateDiff 13 20 [1] = row20 := by
  exact iterateDiff_step_at 13 19 20 [1] row19 row20 (by decide) rowChecked19 (by decide)

def row21 : List ℕ := [12, 4, 4, 6, 11, 12, 9, 9, 7, 1, 0, 0, 0, 1, 5, 9, 4, 9, 6, 7, 3, 1]
theorem rowChecked21 : iterateDiff 13 21 [1] = row21 := by
  exact iterateDiff_step_at 13 20 21 [1] row20 row21 (by decide) rowChecked20 (by decide)

def row22 : List ℕ := [1, 4, 5, 6, 3, 4, 1, 2, 11, 10, 1, 0, 0, 12, 4, 4, 6, 11, 12, 9, 9, 7, 1]
theorem rowChecked22 : iterateDiff 13 22 [1] = row22 := by
  exact iterateDiff_step_at 13 21 22 [1] row21 row22 (by decide) rowChecked21 (by decide)

def row23 : List ℕ := [12, 6, 2, 7, 4, 5, 10, 11, 7, 2, 12, 1, 0, 1, 4, 5, 6, 3, 4, 1, 2, 11, 10, 1]
theorem rowChecked23 : iterateDiff 13 23 [1] = row23 := by
  exact iterateDiff_step_at 13 22 23 [1] row22 row23 (by decide) rowChecked22 (by decide)

def row24 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 12, 6, 2, 7, 4, 5, 10, 11, 7, 2, 12, 1]
theorem rowChecked24 : iterateDiff 13 24 [1] = row24 := by
  exact iterateDiff_step_at 13 23 24 [1] row23 row24 (by decide) rowChecked23 (by decide)

def row25 : List ℕ := [12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked25 : iterateDiff 13 25 [1] = row25 := by
  exact iterateDiff_step_at 13 24 25 [1] row24 row25 (by decide) rowChecked24 (by decide)

def row26 : List ℕ := [1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked26 : iterateDiff 13 26 [1] = row26 := by
  exact iterateDiff_step_at 13 25 26 [1] row25 row26 (by decide) rowChecked25 (by decide)

def row27 : List ℕ := [12, 7, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1]
theorem rowChecked27 : iterateDiff 13 27 [1] = row27 := by
  exact iterateDiff_step_at 13 26 27 [1] row26 row27 (by decide) rowChecked26 (by decide)

def row28 : List ℕ := [1, 11, 12, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 11, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 1]
theorem rowChecked28 : iterateDiff 13 28 [1] = row28 := by
  exact iterateDiff_step_at 13 27 28 [1] row27 row28 (by decide) rowChecked27 (by decide)

def row29 : List ℕ := [12, 5, 1, 0, 11, 1, 0, 0, 0, 0, 0, 0, 0, 2, 9, 11, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 12, 7, 7, 1]
theorem rowChecked29 : iterateDiff 13 29 [1] = row29 := by
  exact iterateDiff_step_at 13 28 29 [1] row28 row29 (by decide) rowChecked28 (by decide)

def row30 : List ℕ := [1, 2, 2, 1, 10, 5, 1, 0, 0, 0, 0, 0, 0, 11, 10, 2, 0, 9, 2, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 3, 1]
theorem rowChecked30 : iterateDiff 13 30 [1] = row30 := by
  exact iterateDiff_step_at 13 29 30 [1] row29 row30 (by decide) rowChecked29 (by decide)

def row31 : List ℕ := [12, 10, 9, 11, 3, 6, 11, 1, 0, 0, 0, 0, 0, 2, 4, 4, 2, 7, 10, 2, 0, 0, 0, 0, 0, 0, 12, 5, 1, 0, 11, 1]
theorem rowChecked31 : iterateDiff 13 31 [1] = row31 := by
  exact iterateDiff_step_at 13 30 31 [1] row30 row31 (by decide) rowChecked30 (by decide)

def row32 : List ℕ := [1, 5, 9, 4, 9, 6, 7, 3, 1, 0, 0, 0, 0, 11, 7, 5, 9, 6, 12, 9, 2, 0, 0, 0, 0, 0, 1, 2, 2, 1, 10, 5, 1]
theorem rowChecked32 : iterateDiff 13 32 [1] = row32 := by
  exact iterateDiff_step_at 13 31 32 [1] row31 row32 (by decide) rowChecked31 (by decide)

def row33 : List ℕ := [12, 4, 4, 6, 11, 12, 9, 9, 7, 1, 0, 0, 0, 2, 10, 5, 8, 5, 12, 1, 6, 2, 0, 0, 0, 0, 12, 10, 9, 11, 3, 6, 11, 1]
theorem rowChecked33 : iterateDiff 13 33 [1] = row33 := by
  exact iterateDiff_step_at 13 32 33 [1] row32 row33 (by decide) rowChecked32 (by decide)

def row34 : List ℕ := [1, 4, 5, 6, 3, 4, 1, 2, 11, 10, 1, 0, 0, 11, 8, 8, 12, 9, 11, 5, 5, 1, 2, 0, 0, 0, 1, 5, 9, 4, 9, 6, 7, 3, 1]
theorem rowChecked34 : iterateDiff 13 34 [1] = row34 := by
  exact iterateDiff_step_at 13 33 34 [1] row33 row34 (by decide) rowChecked33 (by decide)

def row35 : List ℕ := [12, 6, 2, 7, 4, 5, 10, 11, 7, 2, 12, 1, 0, 2, 8, 10, 12, 6, 8, 2, 4, 9, 7, 2, 0, 0, 12, 4, 4, 6, 11, 12, 9, 9, 7, 1]
theorem rowChecked35 : iterateDiff 13 35 [1] = row35 := by
  exact iterateDiff_step_at 13 34 35 [1] row34 row35 (by decide) rowChecked34 (by decide)

def row36 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 4, 1, 8, 10, 7, 9, 1, 4, 11, 2, 0, 1, 4, 5, 6, 3, 4, 1, 2, 11, 10, 1]
theorem rowChecked36 : iterateDiff 13 36 [1] = row36 := by
  exact iterateDiff_step_at 13 35 36 [1] row35 row36 (by decide) rowChecked35 (by decide)

def row37 : List ℕ := [12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 12, 6, 2, 7, 4, 5, 10, 11, 7, 2, 12, 1]
theorem rowChecked37 : iterateDiff 13 37 [1] = row37 := by
  exact iterateDiff_step_at 13 36 37 [1] row36 row37 (by decide) rowChecked36 (by decide)

def row38 : List ℕ := [1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked38 : iterateDiff 13 38 [1] = row38 := by
  exact iterateDiff_step_at 13 37 38 [1] row37 row38 (by decide) rowChecked37 (by decide)

def row39 : List ℕ := [12, 7, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked39 : iterateDiff 13 39 [1] = row39 := by
  exact iterateDiff_step_at 13 38 39 [1] row38 row39 (by decide) rowChecked38 (by decide)

def row40 : List ℕ := [1, 11, 12, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 8, 8, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1]
theorem rowChecked40 : iterateDiff 13 40 [1] = row40 := by
  exact iterateDiff_step_at 13 39 40 [1] row39 row40 (by decide) rowChecked39 (by decide)

def row41 : List ℕ := [12, 5, 1, 0, 11, 1, 0, 0, 0, 0, 0, 0, 0, 3, 7, 10, 9, 3, 0, 0, 0, 0, 0, 0, 0, 0, 10, 8, 8, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 1]
theorem rowChecked41 : iterateDiff 13 41 [1] = row41 := by
  exact iterateDiff_step_at 13 40 41 [1] row40 row41 (by decide) rowChecked40 (by decide)

def row42 : List ℕ := [1, 2, 2, 1, 10, 5, 1, 0, 0, 0, 0, 0, 0, 10, 2, 3, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 3, 7, 10, 9, 3, 0, 0, 0, 0, 0, 0, 0, 0, 12, 7, 7, 1]
theorem rowChecked42 : iterateDiff 13 42 [1] = row42 := by
  exact iterateDiff_step_at 13 41 42 [1] row41 row42 (by decide) rowChecked41 (by decide)

def row43 : List ℕ := [12, 10, 9, 11, 3, 6, 11, 1, 0, 0, 0, 0, 0, 3, 6, 6, 3, 4, 2, 3, 0, 0, 0, 0, 0, 0, 10, 2, 3, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 3, 1]
theorem rowChecked43 : iterateDiff 13 43 [1] = row43 := by
  exact iterateDiff_step_at 13 42 43 [1] row42 row43 (by decide) rowChecked42 (by decide)

def row44 : List ℕ := [1, 5, 9, 4, 9, 6, 7, 3, 1, 0, 0, 0, 0, 10, 4, 1, 7, 9, 5, 7, 3, 0, 0, 0, 0, 0, 3, 6, 6, 3, 4, 2, 3, 0, 0, 0, 0, 0, 0, 12, 5, 1, 0, 11, 1]
theorem rowChecked44 : iterateDiff 13 44 [1] = row44 := by
  exact iterateDiff_step_at 13 43 44 [1] row43 row44 (by decide) rowChecked43 (by decide)

def row45 : List ℕ := [12, 4, 4, 6, 11, 12, 9, 9, 7, 1, 0, 0, 0, 3, 2, 1, 12, 1, 5, 8, 9, 3, 0, 0, 0, 0, 10, 4, 1, 7, 9, 5, 7, 3, 0, 0, 0, 0, 0, 1, 2, 2, 1, 10, 5, 1]
theorem rowChecked45 : iterateDiff 13 45 [1] = row45 := by
  exact iterateDiff_step_at 13 44 45 [1] row44 row45 (by decide) rowChecked44 (by decide)

def row46 : List ℕ := [1, 4, 5, 6, 3, 4, 1, 2, 11, 10, 1, 0, 0, 10, 12, 12, 5, 7, 10, 1, 1, 8, 3, 0, 0, 0, 3, 2, 1, 12, 1, 5, 8, 9, 3, 0, 0, 0, 0, 12, 10, 9, 11, 3, 6, 11, 1]
theorem rowChecked46 : iterateDiff 13 46 [1] = row46 := by
  exact iterateDiff_step_at 13 45 46 [1] row45 row46 (by decide) rowChecked45 (by decide)

def row47 : List ℕ := [12, 6, 2, 7, 4, 5, 10, 11, 7, 2, 12, 1, 0, 3, 12, 2, 5, 9, 12, 3, 6, 7, 4, 3, 0, 0, 10, 12, 12, 5, 7, 10, 1, 1, 8, 3, 0, 0, 0, 1, 5, 9, 4, 9, 6, 7, 3, 1]
theorem rowChecked47 : iterateDiff 13 47 [1] = row47 := by
  exact iterateDiff_step_at 13 46 47 [1] row46 row47 (by decide) rowChecked46 (by decide)

def row48 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 5, 6, 8, 12, 2, 4, 7, 8, 6, 10, 3, 0, 3, 12, 2, 5, 9, 12, 3, 6, 7, 4, 3, 0, 0, 12, 4, 4, 6, 11, 12, 9, 9, 7, 1]
theorem rowChecked48 : iterateDiff 13 48 [1] = row48 := by
  exact iterateDiff_step_at 13 47 48 [1] row47 row48 (by decide) rowChecked47 (by decide)

def row49 : List ℕ := [12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 5, 6, 8, 12, 2, 4, 7, 8, 6, 10, 3, 0, 1, 4, 5, 6, 3, 4, 1, 2, 11, 10, 1]
theorem rowChecked49 : iterateDiff 13 49 [1] = row49 := by
  exact iterateDiff_step_at 13 48 49 [1] row48 row49 (by decide) rowChecked48 (by decide)

def row50 : List ℕ := [1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 12, 6, 2, 7, 4, 5, 10, 11, 7, 2, 12, 1]
theorem rowChecked50 : iterateDiff 13 50 [1] = row50 := by
  exact iterateDiff_step_at 13 49 50 [1] row49 row50 (by decide) rowChecked49 (by decide)

def row51 : List ℕ := [12, 7, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked51 : iterateDiff 13 51 [1] = row51 := by
  exact iterateDiff_step_at 13 50 51 [1] row50 row51 (by decide) rowChecked50 (by decide)

def row52 : List ℕ := [1, 11, 12, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 9, 2, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 8, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked52 : iterateDiff 13 52 [1] = row52 := by
  exact iterateDiff_step_at 13 51 52 [1] row51 row52 (by decide) rowChecked51 (by decide)

def row53 : List ℕ := [12, 5, 1, 0, 11, 1, 0, 0, 0, 0, 0, 0, 0, 4, 5, 9, 12, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1]
theorem rowChecked53 : iterateDiff 13 53 [1] = row53 := by
  exact iterateDiff_step_at 13 52 53 [1] row52 row53 (by decide) rowChecked52 (by decide)

def row54 : List ℕ := [1, 2, 2, 1, 10, 5, 1, 0, 0, 0, 0, 0, 0, 9, 7, 4, 0, 5, 4, 0, 0, 0, 0, 0, 0, 0, 6, 1, 7, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 9, 2, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 1]
theorem rowChecked54 : iterateDiff 13 54 [1] = row54 := by
  exact iterateDiff_step_at 13 53 54 [1] row53 row54 (by decide) rowChecked53 (by decide)

def row55 : List ℕ := [12, 10, 9, 11, 3, 6, 11, 1, 0, 0, 0, 0, 0, 4, 8, 8, 4, 1, 7, 4, 0, 0, 0, 0, 0, 0, 7, 4, 6, 0, 1, 6, 0, 0, 0, 0, 0, 0, 0, 4, 5, 9, 12, 4, 0, 0, 0, 0, 0, 0, 0, 0, 12, 7, 7, 1]
theorem rowChecked55 : iterateDiff 13 55 [1] = row55 := by
  exact iterateDiff_step_at 13 54 55 [1] row54 row55 (by decide) rowChecked54 (by decide)

def row56 : List ℕ := [1, 5, 9, 4, 9, 6, 7, 3, 1, 0, 0, 0, 0, 9, 1, 10, 5, 12, 11, 5, 4, 0, 0, 0, 0, 0, 6, 12, 12, 6, 8, 4, 6, 0, 0, 0, 0, 0, 0, 9, 7, 4, 0, 5, 4, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 3, 1]
theorem rowChecked56 : iterateDiff 13 56 [1] = row56 := by
  exact iterateDiff_step_at 13 55 56 [1] row55 row56 (by decide) rowChecked55 (by decide)

def row57 : List ℕ := [12, 4, 4, 6, 11, 12, 9, 9, 7, 1, 0, 0, 0, 4, 7, 10, 3, 10, 11, 2, 12, 4, 0, 0, 0, 0, 7, 8, 2, 1, 5, 10, 1, 6, 0, 0, 0, 0, 0, 4, 8, 8, 4, 1, 7, 4, 0, 0, 0, 0, 0, 0, 12, 5, 1, 0, 11, 1]
theorem rowChecked57 : iterateDiff 13 57 [1] = row57 := by
  exact iterateDiff_step_at 13 56 57 [1] row56 row57 (by decide) rowChecked56 (by decide)

def row58 : List ℕ := [1, 4, 5, 6, 3, 4, 1, 2, 11, 10, 1, 0, 0, 9, 3, 3, 11, 5, 9, 10, 10, 2, 4, 0, 0, 0, 6, 4, 2, 11, 2, 10, 3, 5, 6, 0, 0, 0, 0, 9, 1, 10, 5, 12, 11, 5, 4, 0, 0, 0, 0, 0, 1, 2, 2, 1, 10, 5, 1]
theorem rowChecked58 : iterateDiff 13 58 [1] = row58 := by
  exact iterateDiff_step_at 13 57 58 [1] row57 row58 (by decide) rowChecked57 (by decide)

def row59 : List ℕ := [12, 6, 2, 7, 4, 5, 10, 11, 7, 2, 12, 1, 0, 4, 3, 7, 11, 12, 3, 4, 8, 5, 1, 4, 0, 0, 7, 11, 11, 10, 1, 7, 2, 2, 3, 6, 0, 0, 0, 4, 7, 10, 3, 10, 11, 2, 12, 4, 0, 0, 0, 0, 12, 10, 9, 11, 3, 6, 11, 1]
theorem rowChecked59 : iterateDiff 13 59 [1] = row59 := by
  exact iterateDiff_step_at 13 58 59 [1] row58 row59 (by decide) rowChecked58 (by decide)

def row60 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 11, 8, 2, 3, 7, 1, 5, 2, 8, 9, 4, 0, 6, 11, 4, 10, 5, 11, 6, 12, 1, 8, 6, 0, 0, 9, 3, 3, 11, 5, 9, 10, 10, 2, 4, 0, 0, 0, 1, 5, 9, 4, 9, 6, 7, 3, 1]
theorem rowChecked60 : iterateDiff 13 60 [1] = row60 := by
  exact iterateDiff_step_at 13 59 60 [1] row59 row60 (by decide) rowChecked59 (by decide)

def row61 : List ℕ := [12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 7, 10, 12, 3, 11, 4, 8, 1, 3, 12, 7, 6, 0, 4, 3, 7, 11, 12, 3, 4, 8, 5, 1, 4, 0, 0, 12, 4, 4, 6, 11, 12, 9, 9, 7, 1]
theorem rowChecked61 : iterateDiff 13 61 [1] = row61 := by
  exact iterateDiff_step_at 13 60 61 [1] row60 row61 (by decide) rowChecked60 (by decide)

def row62 : List ℕ := [1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 9, 11, 8, 2, 3, 7, 1, 5, 2, 8, 9, 4, 0, 1, 4, 5, 6, 3, 4, 1, 2, 11, 10, 1]
theorem rowChecked62 : iterateDiff 13 62 [1] = row62 := by
  exact iterateDiff_step_at 13 61 62 [1] row61 row62 (by decide) rowChecked61 (by decide)

def row63 : List ℕ := [12, 7, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 11, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 12, 6, 2, 7, 4, 5, 10, 11, 7, 2, 12, 1]
theorem rowChecked63 : iterateDiff 13 63 [1] = row63 := by
  exact iterateDiff_step_at 13 62 63 [1] row62 row63 (by decide) rowChecked62 (by decide)

def row64 : List ℕ := [1, 11, 12, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 9, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 9, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked64 : iterateDiff 13 64 [1] = row64 := by
  exact iterateDiff_step_at 13 63 64 [1] row63 row64 (by decide) rowChecked63 (by decide)

def row65 : List ℕ := [12, 5, 1, 0, 11, 1, 0, 0, 0, 0, 0, 0, 0, 5, 3, 8, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 5, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 9, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked65 : iterateDiff 13 65 [1] = row65 := by
  exact iterateDiff_step_at 13 64 65 [1] row64 row65 (by decide) rowChecked64 (by decide)

def row66 : List ℕ := [1, 2, 2, 1, 10, 5, 1, 0, 0, 0, 0, 0, 0, 8, 12, 5, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 10, 6, 3, 4, 10, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 5, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 11, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1]
theorem rowChecked66 : iterateDiff 13 66 [1] = row66 := by
  exact iterateDiff_step_at 13 65 66 [1] row65 row66 (by decide) rowChecked65 (by decide)

def row67 : List ℕ := [12, 10, 9, 11, 3, 6, 11, 1, 0, 0, 0, 0, 0, 5, 10, 10, 5, 11, 12, 5, 0, 0, 0, 0, 0, 0, 3, 11, 10, 0, 6, 10, 0, 0, 0, 0, 0, 0, 0, 10, 6, 3, 4, 10, 0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 9, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 1]
theorem rowChecked67 : iterateDiff 13 67 [1] = row67 := by
  exact iterateDiff_step_at 13 66 67 [1] row66 row67 (by decide) rowChecked66 (by decide)

def row68 : List ℕ := [1, 5, 9, 4, 9, 6, 7, 3, 1, 0, 0, 0, 0, 8, 11, 6, 3, 2, 4, 3, 5, 0, 0, 0, 0, 0, 10, 7, 7, 10, 9, 11, 10, 0, 0, 0, 0, 0, 0, 3, 11, 10, 0, 6, 10, 0, 0, 0, 0, 0, 0, 0, 5, 3, 8, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 12, 7, 7, 1]
theorem rowChecked68 : iterateDiff 13 68 [1] = row68 := by
  exact iterateDiff_step_at 13 67 68 [1] row67 row68 (by decide) rowChecked67 (by decide)

def row69 : List ℕ := [12, 4, 4, 6, 11, 12, 9, 9, 7, 1, 0, 0, 0, 5, 12, 6, 7, 6, 4, 9, 2, 5, 0, 0, 0, 0, 3, 9, 12, 6, 4, 8, 6, 10, 0, 0, 0, 0, 0, 10, 7, 7, 10, 9, 11, 10, 0, 0, 0, 0, 0, 0, 8, 12, 5, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 3, 1]
theorem rowChecked69 : iterateDiff 13 69 [1] = row69 := by
  exact iterateDiff_step_at 13 68 69 [1] row68 row69 (by decide) rowChecked68 (by decide)

def row70 : List ℕ := [1, 4, 5, 6, 3, 4, 1, 2, 11, 10, 1, 0, 0, 8, 7, 7, 4, 3, 8, 6, 6, 9, 5, 0, 0, 0, 10, 11, 12, 1, 12, 8, 5, 4, 10, 0, 0, 0, 0, 3, 9, 12, 6, 4, 8, 6, 10, 0, 0, 0, 0, 0, 5, 10, 10, 5, 11, 12, 5, 0, 0, 0, 0, 0, 0, 12, 5, 1, 0, 11, 1]
theorem rowChecked70 : iterateDiff 13 70 [1] = row70 := by
  exact iterateDiff_step_at 13 69 70 [1] row69 row70 (by decide) rowChecked69 (by decide)

def row71 : List ℕ := [12, 6, 2, 7, 4, 5, 10, 11, 7, 2, 12, 1, 0, 5, 7, 12, 4, 2, 7, 5, 10, 3, 11, 5, 0, 0, 3, 1, 1, 8, 6, 3, 12, 12, 5, 10, 0, 0, 0, 10, 11, 12, 1, 12, 8, 5, 4, 10, 0, 0, 0, 0, 8, 11, 6, 3, 2, 4, 3, 5, 0, 0, 0, 0, 0, 1, 2, 2, 1, 10, 5, 1]
theorem rowChecked71 : iterateDiff 13 71 [1] = row71 := by
  exact iterateDiff_step_at 13 70 71 [1] row70 row71 (by decide) rowChecked70 (by decide)

def row72 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 4, 10, 9, 7, 12, 11, 3, 9, 10, 8, 5, 0, 10, 1, 11, 8, 4, 1, 10, 7, 6, 9, 10, 0, 0, 3, 1, 1, 8, 6, 3, 12, 12, 5, 10, 0, 0, 0, 5, 12, 6, 7, 6, 4, 9, 2, 5, 0, 0, 0, 0, 12, 10, 9, 11, 3, 6, 11, 1]
theorem rowChecked72 : iterateDiff 13 72 [1] = row72 := by
  exact iterateDiff_step_at 13 71 72 [1] row71 row72 (by decide) rowChecked71 (by decide)

def row73 : List ℕ := [12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 8, 7, 5, 1, 11, 9, 6, 5, 7, 3, 10, 0, 10, 1, 11, 8, 4, 1, 10, 7, 6, 9, 10, 0, 0, 8, 7, 7, 4, 3, 8, 6, 6, 9, 5, 0, 0, 0, 1, 5, 9, 4, 9, 6, 7, 3, 1]
theorem rowChecked73 : iterateDiff 13 73 [1] = row73 := by
  exact iterateDiff_step_at 13 72 73 [1] row72 row73 (by decide) rowChecked72 (by decide)

end RowsP13
