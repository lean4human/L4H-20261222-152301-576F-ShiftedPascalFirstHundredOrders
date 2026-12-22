import Assembly
open Polynomial ShiftedPascal ShiftedPascal.Dense
theorem order11 : Irreducible (pascal ℚ 11).charpoly := by
  apply certifyOrder 11 (by decide) [(2, [[1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]])]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w
    refine ⟨by norm_num, ?_, by decide⟩
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    decide
  · decide

theorem order12 : Irreducible (pascal ℚ 12).charpoly := by
  apply certifyOrder 12 (by decide) [(2, [[1, 1, 1], [1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1]]), (3, [[2, 2, 0, 1], [2, 1, 1, 2, 1], [1, 0, 0, 2, 1, 1]])]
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

theorem order13 : Irreducible (pascal ℚ 13).charpoly := by
  apply certifyOrder 13 (by decide) [(2, [[1, 1], [1, 0, 1, 1], [1, 0, 1, 0, 1, 0, 0, 0, 1, 1]]), (3, [[2, 0, 1, 1], [1, 2, 1, 0, 0, 2, 1, 1, 0, 1, 1]]), (5, [[2, 4, 1], [2, 4, 1, 1, 0, 1, 3, 1, 4, 0, 0, 1]])]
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
      rcases hf with hf | hf <;> subst f <;> decide
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf <;> subst f <;> decide
  · decide

theorem order14 : Irreducible (pascal ℚ 14).charpoly := by
  apply certifyOrder 14 (by decide) [(2, [[1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]])]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w
    refine ⟨by norm_num, ?_, by decide⟩
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    decide
  · decide

theorem order15 : Irreducible (pascal ℚ 15).charpoly := by
  apply certifyOrder 15 (by decide) [(2, [[1, 0, 1, 0, 0, 1], [1, 0, 0, 1, 0, 1], [1, 1, 1, 1, 0, 1]]), (3, [[2, 1, 1], [1, 0, 1, 0, 1, 1, 2, 0, 2, 0, 2, 1, 2, 1]])]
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
