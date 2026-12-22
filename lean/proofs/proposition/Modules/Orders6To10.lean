import Assembly
open Polynomial ShiftedPascal ShiftedPascal.Dense
theorem order6 : Irreducible (pascal ℚ 6).charpoly := by
  apply certifyOrder 6 (by decide) [(2, [[1, 1, 1, 0, 0, 1, 1]])]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w
    refine ⟨by norm_num, ?_, by decide⟩
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    decide
  · decide

theorem order7 : Irreducible (pascal ℚ 7).charpoly := by
  apply certifyOrder 7 (by decide) [(3, [[1, 1], [1, 1], [2, 0, 1, 1, 0, 1]]), (11, [[5, 10, 1, 1], [2, 6, 10, 4, 1]])]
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

theorem order8 : Irreducible (pascal ℚ 8).charpoly := by
  apply certifyOrder 8 (by decide) [(2, [[1, 0, 0, 1, 1], [1, 1, 1, 1, 1]]), (5, [[1, 0, 0, 0, 1, 4, 2, 4, 1]])]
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
      subst f
      decide
  · decide

theorem order9 : Irreducible (pascal ℚ 9).charpoly := by
  apply certifyOrder 9 (by decide) [(2, [[1, 1, 0, 1, 1, 1, 0, 0, 1, 1]])]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst w
    refine ⟨by norm_num, ?_, by decide⟩
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    decide
  · decide

theorem order10 : Irreducible (pascal ℚ 10).charpoly := by
  apply certifyOrder 10 (by decide) [(2, [[1, 1], [1, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1]]), (3, [[1, 1], [1, 0, 1], [1, 2, 1, 1, 0, 1, 1, 1]]), (5, [[1, 1], [4, 1], [1, 2, 2, 1, 1], [4, 0, 0, 4, 1]]), (11, [[1, 0, 1], [3, 0, 1], [4, 0, 1], [5, 0, 1], [9, 0, 1]])]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw | hw <;> subst w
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
      rcases hf with hf | hf | hf | hf <;> subst f <;> decide
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf | hf | hf <;> subst f <;> decide
  · decide
