import Assembly
open Polynomial ShiftedPascal ShiftedPascal.Dense
theorem order16 : Irreducible (pascal ℚ 16).charpoly := by
  apply certifyOrder 16 (by decide) [(2, [[1, 1], [1, 1, 1, 0, 1, 1], [1, 1, 0, 1, 1, 1], [1, 0, 1, 1, 1, 1]]), (3, [[1, 1], [1, 0, 1, 1, 0, 1, 1], [1, 2, 1, 0, 1, 0, 0, 1, 0, 1]]), (7, [[3, 2, 6, 1], [5, 1, 0, 0, 0, 0, 0, 4, 2, 3, 5, 4, 5, 1]])]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw <;> subst w
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf <;> subst f <;> decide
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f <;> decide
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f <;> decide
  · decide

theorem order17 : Irreducible (pascal ℚ 17).charpoly := by
  apply certifyOrder 17 (by decide) [(2, [[1, 1, 1], [1, 1, 0, 1], [1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1]]), (3, [[2, 2, 2, 1, 1, 2, 2, 1], [1, 1, 1, 0, 1, 2, 2, 2, 2, 1, 1]])]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw <;> subst w
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f <;> decide
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f <;> decide
  · decide

theorem order18 : Irreducible (pascal ℚ 18).charpoly := by
  apply certifyOrder 18 (by decide) [(2, [[1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1]])]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w
    refine ⟨by norm_num, ?_, by decide⟩
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    decide
  · decide

theorem order19 : Irreducible (pascal ℚ 19).charpoly := by
  apply certifyOrder 19 (by decide) [(2, [[1, 1], [1, 1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1]]), (3, [[2, 1], [2, 2, 1], [2, 1, 1, 0, 1, 1, 1, 2, 1, 2, 0, 2, 2, 0, 2, 1, 1]]), (5, [[2, 4, 1], [4, 1, 4, 2, 3, 3, 3, 1], [3, 1, 1, 3, 0, 4, 4, 4, 2, 3, 1]])]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw <;> subst w
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f <;> decide
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f <;> decide
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f <;> decide
  · decide

theorem order20 : Irreducible (pascal ℚ 20).charpoly := by
  apply certifyOrder 20 (by decide) [(2, [[1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1], [1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1]]), (3, [[1, 1], [1, 1], [1, 1, 1, 0, 2, 2, 0, 1, 2, 2, 2, 0, 2, 2, 2, 0, 1, 1, 1]])]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw <;> subst w
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f <;> decide
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf <;> subst f <;> decide
  · decide
