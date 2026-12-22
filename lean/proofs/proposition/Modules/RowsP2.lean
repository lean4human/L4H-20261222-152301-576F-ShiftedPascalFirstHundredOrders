import DiffList
open ShiftedPascal.Dense
namespace RowsP2
def row0 : List ℕ := [1]
theorem rowChecked0 : iterateDiff 2 0 [1] = row0 := rfl
def row1 : List ℕ := [1, 1]
theorem rowChecked1 : iterateDiff 2 1 [1] = row1 := by
  exact iterateDiff_step_at 2 0 1 [1] row0 row1 (by decide) rowChecked0 (by decide)

def row2 : List ℕ := [1, 1, 1]
theorem rowChecked2 : iterateDiff 2 2 [1] = row2 := by
  exact iterateDiff_step_at 2 1 2 [1] row1 row2 (by decide) rowChecked1 (by decide)

def row3 : List ℕ := [1, 1, 0, 1]
theorem rowChecked3 : iterateDiff 2 3 [1] = row3 := by
  exact iterateDiff_step_at 2 2 3 [1] row2 row3 (by decide) rowChecked2 (by decide)

def row4 : List ℕ := [1, 1, 1, 0, 1]
theorem rowChecked4 : iterateDiff 2 4 [1] = row4 := by
  exact iterateDiff_step_at 2 3 4 [1] row3 row4 (by decide) rowChecked3 (by decide)

def row5 : List ℕ := [1, 1, 0, 1, 1, 1]
theorem rowChecked5 : iterateDiff 2 5 [1] = row5 := by
  exact iterateDiff_step_at 2 4 5 [1] row4 row5 (by decide) rowChecked4 (by decide)

def row6 : List ℕ := [1, 1, 1, 0, 0, 1, 1]
theorem rowChecked6 : iterateDiff 2 6 [1] = row6 := by
  exact iterateDiff_step_at 2 5 6 [1] row5 row6 (by decide) rowChecked5 (by decide)

def row7 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked7 : iterateDiff 2 7 [1] = row7 := by
  exact iterateDiff_step_at 2 6 7 [1] row6 row7 (by decide) rowChecked6 (by decide)

def row8 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked8 : iterateDiff 2 8 [1] = row8 := by
  exact iterateDiff_step_at 2 7 8 [1] row7 row8 (by decide) rowChecked7 (by decide)

def row9 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1]
theorem rowChecked9 : iterateDiff 2 9 [1] = row9 := by
  exact iterateDiff_step_at 2 8 9 [1] row8 row9 (by decide) rowChecked8 (by decide)

def row10 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1]
theorem rowChecked10 : iterateDiff 2 10 [1] = row10 := by
  exact iterateDiff_step_at 2 9 10 [1] row9 row10 (by decide) rowChecked9 (by decide)

def row11 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked11 : iterateDiff 2 11 [1] = row11 := by
  exact iterateDiff_step_at 2 10 11 [1] row10 row11 (by decide) rowChecked10 (by decide)

def row12 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked12 : iterateDiff 2 12 [1] = row12 := by
  exact iterateDiff_step_at 2 11 12 [1] row11 row12 (by decide) rowChecked11 (by decide)

def row13 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked13 : iterateDiff 2 13 [1] = row13 := by
  exact iterateDiff_step_at 2 12 13 [1] row12 row13 (by decide) rowChecked12 (by decide)

def row14 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked14 : iterateDiff 2 14 [1] = row14 := by
  exact iterateDiff_step_at 2 13 14 [1] row13 row14 (by decide) rowChecked13 (by decide)

def row15 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked15 : iterateDiff 2 15 [1] = row15 := by
  exact iterateDiff_step_at 2 14 15 [1] row14 row15 (by decide) rowChecked14 (by decide)

def row16 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked16 : iterateDiff 2 16 [1] = row16 := by
  exact iterateDiff_step_at 2 15 16 [1] row15 row16 (by decide) rowChecked15 (by decide)

def row17 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked17 : iterateDiff 2 17 [1] = row17 := by
  exact iterateDiff_step_at 2 16 17 [1] row16 row17 (by decide) rowChecked16 (by decide)

def row18 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked18 : iterateDiff 2 18 [1] = row18 := by
  exact iterateDiff_step_at 2 17 18 [1] row17 row18 (by decide) rowChecked17 (by decide)

def row19 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked19 : iterateDiff 2 19 [1] = row19 := by
  exact iterateDiff_step_at 2 18 19 [1] row18 row19 (by decide) rowChecked18 (by decide)

def row20 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked20 : iterateDiff 2 20 [1] = row20 := by
  exact iterateDiff_step_at 2 19 20 [1] row19 row20 (by decide) rowChecked19 (by decide)

def row21 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1]
theorem rowChecked21 : iterateDiff 2 21 [1] = row21 := by
  exact iterateDiff_step_at 2 20 21 [1] row20 row21 (by decide) rowChecked20 (by decide)

def row22 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1]
theorem rowChecked22 : iterateDiff 2 22 [1] = row22 := by
  exact iterateDiff_step_at 2 21 22 [1] row21 row22 (by decide) rowChecked21 (by decide)

def row23 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked23 : iterateDiff 2 23 [1] = row23 := by
  exact iterateDiff_step_at 2 22 23 [1] row22 row23 (by decide) rowChecked22 (by decide)

def row24 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked24 : iterateDiff 2 24 [1] = row24 := by
  exact iterateDiff_step_at 2 23 24 [1] row23 row24 (by decide) rowChecked23 (by decide)

def row25 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1]
theorem rowChecked25 : iterateDiff 2 25 [1] = row25 := by
  exact iterateDiff_step_at 2 24 25 [1] row24 row25 (by decide) rowChecked24 (by decide)

def row26 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]
theorem rowChecked26 : iterateDiff 2 26 [1] = row26 := by
  exact iterateDiff_step_at 2 25 26 [1] row25 row26 (by decide) rowChecked25 (by decide)

def row27 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked27 : iterateDiff 2 27 [1] = row27 := by
  exact iterateDiff_step_at 2 26 27 [1] row26 row27 (by decide) rowChecked26 (by decide)

def row28 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked28 : iterateDiff 2 28 [1] = row28 := by
  exact iterateDiff_step_at 2 27 28 [1] row27 row28 (by decide) rowChecked27 (by decide)

def row29 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked29 : iterateDiff 2 29 [1] = row29 := by
  exact iterateDiff_step_at 2 28 29 [1] row28 row29 (by decide) rowChecked28 (by decide)

def row30 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked30 : iterateDiff 2 30 [1] = row30 := by
  exact iterateDiff_step_at 2 29 30 [1] row29 row30 (by decide) rowChecked29 (by decide)

def row31 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked31 : iterateDiff 2 31 [1] = row31 := by
  exact iterateDiff_step_at 2 30 31 [1] row30 row31 (by decide) rowChecked30 (by decide)

def row32 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked32 : iterateDiff 2 32 [1] = row32 := by
  exact iterateDiff_step_at 2 31 32 [1] row31 row32 (by decide) rowChecked31 (by decide)

def row33 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked33 : iterateDiff 2 33 [1] = row33 := by
  exact iterateDiff_step_at 2 32 33 [1] row32 row33 (by decide) rowChecked32 (by decide)

def row34 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked34 : iterateDiff 2 34 [1] = row34 := by
  exact iterateDiff_step_at 2 33 34 [1] row33 row34 (by decide) rowChecked33 (by decide)

def row35 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked35 : iterateDiff 2 35 [1] = row35 := by
  exact iterateDiff_step_at 2 34 35 [1] row34 row35 (by decide) rowChecked34 (by decide)

def row36 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked36 : iterateDiff 2 36 [1] = row36 := by
  exact iterateDiff_step_at 2 35 36 [1] row35 row36 (by decide) rowChecked35 (by decide)

def row37 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]
theorem rowChecked37 : iterateDiff 2 37 [1] = row37 := by
  exact iterateDiff_step_at 2 36 37 [1] row36 row37 (by decide) rowChecked36 (by decide)

def row38 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1]
theorem rowChecked38 : iterateDiff 2 38 [1] = row38 := by
  exact iterateDiff_step_at 2 37 38 [1] row37 row38 (by decide) rowChecked37 (by decide)

def row39 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked39 : iterateDiff 2 39 [1] = row39 := by
  exact iterateDiff_step_at 2 38 39 [1] row38 row39 (by decide) rowChecked38 (by decide)

def row40 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked40 : iterateDiff 2 40 [1] = row40 := by
  exact iterateDiff_step_at 2 39 40 [1] row39 row40 (by decide) rowChecked39 (by decide)

def row41 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1]
theorem rowChecked41 : iterateDiff 2 41 [1] = row41 := by
  exact iterateDiff_step_at 2 40 41 [1] row40 row41 (by decide) rowChecked40 (by decide)

def row42 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1]
theorem rowChecked42 : iterateDiff 2 42 [1] = row42 := by
  exact iterateDiff_step_at 2 41 42 [1] row41 row42 (by decide) rowChecked41 (by decide)

def row43 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked43 : iterateDiff 2 43 [1] = row43 := by
  exact iterateDiff_step_at 2 42 43 [1] row42 row43 (by decide) rowChecked42 (by decide)

def row44 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked44 : iterateDiff 2 44 [1] = row44 := by
  exact iterateDiff_step_at 2 43 44 [1] row43 row44 (by decide) rowChecked43 (by decide)

def row45 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked45 : iterateDiff 2 45 [1] = row45 := by
  exact iterateDiff_step_at 2 44 45 [1] row44 row45 (by decide) rowChecked44 (by decide)

def row46 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked46 : iterateDiff 2 46 [1] = row46 := by
  exact iterateDiff_step_at 2 45 46 [1] row45 row46 (by decide) rowChecked45 (by decide)

def row47 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked47 : iterateDiff 2 47 [1] = row47 := by
  exact iterateDiff_step_at 2 46 47 [1] row46 row47 (by decide) rowChecked46 (by decide)

def row48 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked48 : iterateDiff 2 48 [1] = row48 := by
  exact iterateDiff_step_at 2 47 48 [1] row47 row48 (by decide) rowChecked47 (by decide)

def row49 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked49 : iterateDiff 2 49 [1] = row49 := by
  exact iterateDiff_step_at 2 48 49 [1] row48 row49 (by decide) rowChecked48 (by decide)

def row50 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked50 : iterateDiff 2 50 [1] = row50 := by
  exact iterateDiff_step_at 2 49 50 [1] row49 row50 (by decide) rowChecked49 (by decide)

def row51 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked51 : iterateDiff 2 51 [1] = row51 := by
  exact iterateDiff_step_at 2 50 51 [1] row50 row51 (by decide) rowChecked50 (by decide)

def row52 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked52 : iterateDiff 2 52 [1] = row52 := by
  exact iterateDiff_step_at 2 51 52 [1] row51 row52 (by decide) rowChecked51 (by decide)

def row53 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1]
theorem rowChecked53 : iterateDiff 2 53 [1] = row53 := by
  exact iterateDiff_step_at 2 52 53 [1] row52 row53 (by decide) rowChecked52 (by decide)

def row54 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1]
theorem rowChecked54 : iterateDiff 2 54 [1] = row54 := by
  exact iterateDiff_step_at 2 53 54 [1] row53 row54 (by decide) rowChecked53 (by decide)

def row55 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked55 : iterateDiff 2 55 [1] = row55 := by
  exact iterateDiff_step_at 2 54 55 [1] row54 row55 (by decide) rowChecked54 (by decide)

def row56 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked56 : iterateDiff 2 56 [1] = row56 := by
  exact iterateDiff_step_at 2 55 56 [1] row55 row56 (by decide) rowChecked55 (by decide)

def row57 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1]
theorem rowChecked57 : iterateDiff 2 57 [1] = row57 := by
  exact iterateDiff_step_at 2 56 57 [1] row56 row57 (by decide) rowChecked56 (by decide)

def row58 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]
theorem rowChecked58 : iterateDiff 2 58 [1] = row58 := by
  exact iterateDiff_step_at 2 57 58 [1] row57 row58 (by decide) rowChecked57 (by decide)

def row59 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked59 : iterateDiff 2 59 [1] = row59 := by
  exact iterateDiff_step_at 2 58 59 [1] row58 row59 (by decide) rowChecked58 (by decide)

def row60 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked60 : iterateDiff 2 60 [1] = row60 := by
  exact iterateDiff_step_at 2 59 60 [1] row59 row60 (by decide) rowChecked59 (by decide)

def row61 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked61 : iterateDiff 2 61 [1] = row61 := by
  exact iterateDiff_step_at 2 60 61 [1] row60 row61 (by decide) rowChecked60 (by decide)

def row62 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked62 : iterateDiff 2 62 [1] = row62 := by
  exact iterateDiff_step_at 2 61 62 [1] row61 row62 (by decide) rowChecked61 (by decide)

def row63 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked63 : iterateDiff 2 63 [1] = row63 := by
  exact iterateDiff_step_at 2 62 63 [1] row62 row63 (by decide) rowChecked62 (by decide)

def row64 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked64 : iterateDiff 2 64 [1] = row64 := by
  exact iterateDiff_step_at 2 63 64 [1] row63 row64 (by decide) rowChecked63 (by decide)

def row65 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked65 : iterateDiff 2 65 [1] = row65 := by
  exact iterateDiff_step_at 2 64 65 [1] row64 row65 (by decide) rowChecked64 (by decide)

def row66 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked66 : iterateDiff 2 66 [1] = row66 := by
  exact iterateDiff_step_at 2 65 66 [1] row65 row66 (by decide) rowChecked65 (by decide)

def row67 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked67 : iterateDiff 2 67 [1] = row67 := by
  exact iterateDiff_step_at 2 66 67 [1] row66 row67 (by decide) rowChecked66 (by decide)

def row68 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked68 : iterateDiff 2 68 [1] = row68 := by
  exact iterateDiff_step_at 2 67 68 [1] row67 row68 (by decide) rowChecked67 (by decide)

def row69 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]
theorem rowChecked69 : iterateDiff 2 69 [1] = row69 := by
  exact iterateDiff_step_at 2 68 69 [1] row68 row69 (by decide) rowChecked68 (by decide)

def row70 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1]
theorem rowChecked70 : iterateDiff 2 70 [1] = row70 := by
  exact iterateDiff_step_at 2 69 70 [1] row69 row70 (by decide) rowChecked69 (by decide)

def row71 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked71 : iterateDiff 2 71 [1] = row71 := by
  exact iterateDiff_step_at 2 70 71 [1] row70 row71 (by decide) rowChecked70 (by decide)

def row72 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked72 : iterateDiff 2 72 [1] = row72 := by
  exact iterateDiff_step_at 2 71 72 [1] row71 row72 (by decide) rowChecked71 (by decide)

def row73 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1]
theorem rowChecked73 : iterateDiff 2 73 [1] = row73 := by
  exact iterateDiff_step_at 2 72 73 [1] row72 row73 (by decide) rowChecked72 (by decide)

def row74 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1]
theorem rowChecked74 : iterateDiff 2 74 [1] = row74 := by
  exact iterateDiff_step_at 2 73 74 [1] row73 row74 (by decide) rowChecked73 (by decide)

def row75 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked75 : iterateDiff 2 75 [1] = row75 := by
  exact iterateDiff_step_at 2 74 75 [1] row74 row75 (by decide) rowChecked74 (by decide)

def row76 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked76 : iterateDiff 2 76 [1] = row76 := by
  exact iterateDiff_step_at 2 75 76 [1] row75 row76 (by decide) rowChecked75 (by decide)

def row77 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked77 : iterateDiff 2 77 [1] = row77 := by
  exact iterateDiff_step_at 2 76 77 [1] row76 row77 (by decide) rowChecked76 (by decide)

def row78 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked78 : iterateDiff 2 78 [1] = row78 := by
  exact iterateDiff_step_at 2 77 78 [1] row77 row78 (by decide) rowChecked77 (by decide)

def row79 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked79 : iterateDiff 2 79 [1] = row79 := by
  exact iterateDiff_step_at 2 78 79 [1] row78 row79 (by decide) rowChecked78 (by decide)

def row80 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked80 : iterateDiff 2 80 [1] = row80 := by
  exact iterateDiff_step_at 2 79 80 [1] row79 row80 (by decide) rowChecked79 (by decide)

def row81 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked81 : iterateDiff 2 81 [1] = row81 := by
  exact iterateDiff_step_at 2 80 81 [1] row80 row81 (by decide) rowChecked80 (by decide)

def row82 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked82 : iterateDiff 2 82 [1] = row82 := by
  exact iterateDiff_step_at 2 81 82 [1] row81 row82 (by decide) rowChecked81 (by decide)

def row83 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked83 : iterateDiff 2 83 [1] = row83 := by
  exact iterateDiff_step_at 2 82 83 [1] row82 row83 (by decide) rowChecked82 (by decide)

def row84 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked84 : iterateDiff 2 84 [1] = row84 := by
  exact iterateDiff_step_at 2 83 84 [1] row83 row84 (by decide) rowChecked83 (by decide)

def row85 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1]
theorem rowChecked85 : iterateDiff 2 85 [1] = row85 := by
  exact iterateDiff_step_at 2 84 85 [1] row84 row85 (by decide) rowChecked84 (by decide)

def row86 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1]
theorem rowChecked86 : iterateDiff 2 86 [1] = row86 := by
  exact iterateDiff_step_at 2 85 86 [1] row85 row86 (by decide) rowChecked85 (by decide)

def row87 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked87 : iterateDiff 2 87 [1] = row87 := by
  exact iterateDiff_step_at 2 86 87 [1] row86 row87 (by decide) rowChecked86 (by decide)

def row88 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1]
theorem rowChecked88 : iterateDiff 2 88 [1] = row88 := by
  exact iterateDiff_step_at 2 87 88 [1] row87 row88 (by decide) rowChecked87 (by decide)

def row89 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1]
theorem rowChecked89 : iterateDiff 2 89 [1] = row89 := by
  exact iterateDiff_step_at 2 88 89 [1] row88 row89 (by decide) rowChecked88 (by decide)

def row90 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]
theorem rowChecked90 : iterateDiff 2 90 [1] = row90 := by
  exact iterateDiff_step_at 2 89 90 [1] row89 row90 (by decide) rowChecked89 (by decide)

def row91 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked91 : iterateDiff 2 91 [1] = row91 := by
  exact iterateDiff_step_at 2 90 91 [1] row90 row91 (by decide) rowChecked90 (by decide)

def row92 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked92 : iterateDiff 2 92 [1] = row92 := by
  exact iterateDiff_step_at 2 91 92 [1] row91 row92 (by decide) rowChecked91 (by decide)

def row93 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked93 : iterateDiff 2 93 [1] = row93 := by
  exact iterateDiff_step_at 2 92 93 [1] row92 row93 (by decide) rowChecked92 (by decide)

def row94 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked94 : iterateDiff 2 94 [1] = row94 := by
  exact iterateDiff_step_at 2 93 94 [1] row93 row94 (by decide) rowChecked93 (by decide)

def row95 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked95 : iterateDiff 2 95 [1] = row95 := by
  exact iterateDiff_step_at 2 94 95 [1] row94 row95 (by decide) rowChecked94 (by decide)

def row96 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem rowChecked96 : iterateDiff 2 96 [1] = row96 := by
  exact iterateDiff_step_at 2 95 96 [1] row95 row96 (by decide) rowChecked95 (by decide)

def row97 : List ℕ := [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
theorem rowChecked97 : iterateDiff 2 97 [1] = row97 := by
  exact iterateDiff_step_at 2 96 97 [1] row96 row97 (by decide) rowChecked96 (by decide)

def row98 : List ℕ := [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]
theorem rowChecked98 : iterateDiff 2 98 [1] = row98 := by
  exact iterateDiff_step_at 2 97 98 [1] row97 row98 (by decide) rowChecked97 (by decide)

def row99 : List ℕ := [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]
theorem rowChecked99 : iterateDiff 2 99 [1] = row99 := by
  exact iterateDiff_step_at 2 98 99 [1] row98 row99 (by decide) rowChecked98 (by decide)

def row100 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1]
theorem rowChecked100 : iterateDiff 2 100 [1] = row100 := by
  exact iterateDiff_step_at 2 99 100 [1] row99 row100 (by decide) rowChecked99 (by decide)

end RowsP2
