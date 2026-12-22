import Assembly
import Target

open Polynomial
open ShiftedPascal ShiftedPascal.Dense

theorem order1 : Irreducible (pascal ℚ 1).charpoly := by
  apply certifyOrder 1 (by decide) []
  · simp
  · decide

theorem order2 : Irreducible (pascal ℚ 2).charpoly := by
  apply certifyOrder 2 (by decide) [(2,[[1,1,1]])]
  · intro w h
    simp only [List.mem_singleton] at h
    subst w
    refine ⟨by norm_num, ?_, by decide⟩
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    decide
  · decide

theorem order3 : Irreducible (pascal ℚ 3).charpoly := by
  apply certifyOrder 3 (by decide) [(2,[[1,1,0,1]])]
  · intro w h
    simp only [List.mem_singleton] at h
    subst w
    refine ⟨by norm_num, ?_, by decide⟩
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    decide
  · decide

theorem order4 : Irreducible (pascal ℚ 4).charpoly := by
  apply certifyOrder 4 (by decide) [(2,[[1,1],[1,0,1,1]]), (3,[[1,0,1,2,1]])]
  · intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> subst w
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with h | h <;> subst f <;> decide
    · refine ⟨by norm_num, ?_, by decide⟩
      intro f hf
      simp only [List.mem_singleton] at hf
      subst f
      decide
  · decide

theorem order5 : Irreducible (pascal ℚ 5).charpoly := by
  apply certifyOrder 5 (by decide) [(2,[[1,1,0,1,1,1]])]
  · intro w h
    simp only [List.mem_singleton] at h
    subst w
    refine ⟨by norm_num, ?_, by decide⟩
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    decide
  · decide
