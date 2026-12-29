import Statement.Bounds.HardComponents.BoundedLabels
import Theoretical.Bounds.Compression.Energy

/-! # Squared energy and Euclidean distance at the input scale -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

theorem point_distance (x y : Block ℝ d 1) :
    energy (x-y) = dist (point x) (point y) ^ 2 := by
  rw [dist_eq_norm,energy_entries,EuclideanSpace.norm_sq_eq,Fin.sum_univ_one]
  rfl

theorem distance_window {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ ε) :
    (a^2 ≤ b^2 ∧ b^2 ≤ (1+ε)^2*a^2) ↔ a ≤ b ∧ b ≤ (1+ε)*a := by
  rw [← mul_pow,sq_le_sq₀ ha hb,sq_le_sq₀ hb (by positivity)]

theorem aspect_iff (X : V → Block ℝ d 1) (hp : 0 ≤ Φ) :
    Aspect X Φ ↔
      ∀ u v, u ≠ v → dist (point (X u)) (point (X v)) ∈ Set.Icc (1:ℝ) Φ := by
  unfold Aspect
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  rw [point_distance,Set.mem_Icc,sq_le_sq₀ dist_nonneg hp]
  refine and_congr ?_ Iff.rfl
  have h : (0:ℝ) ≤ dist (point (X u)) (point (X v)) := dist_nonneg
  simpa only [one_pow] using sq_le_sq₀ (show (0:ℝ) ≤ 1 by norm_num) h

end BoundaryDomains.Bounds.Worst
