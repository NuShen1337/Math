import Theoretical.Foundations.SpectralExample.PlaneRelations
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-! # The retained direction of the positive spectral cutoff -/

noncomputable section
namespace BoundaryDomains.SpectralExample

open Matrix
open scoped Matrix

variable {x : Fin 4 → ℂ} {r : ℝ}

theorem leading_root : (3/4:ℝ)^2 < leading ∧ 5*leading^2 - 5*leading + 1 = 0 := by
  have h : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold leading
  constructor
  · linarith
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem leading_unique (hr : (3/4:ℝ)^2 < r) (h : 5*r^2-5*r+1 = 0) :
    r = leading := by
  have hx : r+leading-1 ≠ 0 := by linarith [leading_root.1]
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (r-leading)*(r+leading-1) = 0 by
    nlinarith [leading_root.2])).resolve_right hx

theorem line_direction (hr : (3/4:ℝ)^2 < r)
    (h : ((secondPlane*firstPlane)ᴴ*(secondPlane*firstPlane)) *ᵥ x = (r:ℂ) • x) :
    x 1 = ratio*x 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  rw [compressed] at h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have h₃ := congrFun h 3
  simp at h₀ h₁ h₂ h₃
  have hr' : r ≠ 0 := by linarith
  refine ⟨?_,h₂.resolve_left hr',h₃.resolve_left hr'⟩
  have he : x 1 = (3-5*(r:ℂ))*x 0 := by linear_combination -5*h₀
  by_cases ha : x 0 = 0
  · simpa [ha] using he
  have hp : (5*(r:ℂ)^2-5*r+1)*x 0 = 0 := by
    linear_combination (2-5*(r:ℂ))*h₀ + h₁
  have hr0 : 5*r^2-5*r+1 = 0 := by exact_mod_cast (mul_eq_zero.mp hp).resolve_right ha
  rwa [leading_unique hr hr0] at he

theorem slope_irrational (q : ℚ) : ratio ≠ (q:ℂ) := by
  intro h
  have hi : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 5 by decide)
  have he : ((Real.sqrt 5:ℝ):ℂ) = (↑(1-2*q:ℚ) : ℂ) := by
    unfold ratio leading at h
    push_cast at h ⊢
    linear_combination -2*h
  exact hi ⟨1-2*q,by exact_mod_cast he.symm⟩

end BoundaryDomains.SpectralExample
