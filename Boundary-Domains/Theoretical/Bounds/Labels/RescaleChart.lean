import Theoretical.Bounds.Labels.PlaneBasis

/-! # Rebasing the scaled simplex and labels at anchor zero -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {c : V → Fin χ} {a : Fin (B+1) → Space B} {t : V → Bool → Space B}

theorem Labels.scale_simplex (h : Labels c u a t) (hα : 0 < α) :
    (∑ j, α • a j) = 0 ∧
    (∀ j, ‖α • a j‖ = α) ∧
    (∀ i j, i ≠ j → ‖α • a i - α • a j‖^2 = 2*α^2*(1+1/(B:ℝ))) ∧
    (∀ j v i, |⟪α⁻¹ • (α • a j), t v i⟫_ℝ| < u) := by
  have hu (j) : ‖α • a j‖ = α := by
    rw [norm_smul,h.unit,mul_one,Real.norm_eq_abs,abs_of_pos hα]
  refine ⟨by rw [← Finset.smul_sum,h.centered,smul_zero],hu,?_,?_⟩
  · intro i j hij
    rw [norm_sub_sq_real,hu,hu,real_inner_smul_left,real_inner_smul_right,h.simplex _ _ hij]
    ring
  intro j v i
  rw [inv_smul_smul₀ hα.ne']
  exact h.overlap j v i

theorem Labels.chart (h : Labels c u a t) (hα : 0 < α) :
    ∃ A : Chart V B, (∀ i, A.axis i = α • a i.succ - α • a 0) ∧
      ∀ v i, A.label v i = α • t v i - α • a 0 := by
  obtain ⟨D,hD⟩ := h.basis hα
  exact ⟨⟨D,fun v i => α • t v i - α • a 0⟩,hD,fun _ _ => rfl⟩

end BoundaryDomains.Bounds.Anchor
