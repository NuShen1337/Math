import Theoretical.Bounds.Labels.PairLabels

/-! # Removing the common coordinate of the standard basis -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {ι : Type} [Fintype ι]

theorem ones_square (ι : Type) [Fintype ι] :
    ⟪ones ι,ones ι⟫_ℝ = Fintype.card ι := by
  rw [ones_inner]
  simp [ones]

theorem centered_plane (i : ι) : centered i ∈ plane ι := by
  have h : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [plane,Submodule.mem_orthogonal_singleton_iff_inner_right,centered,inner_sub_right,
    real_inner_smul_right,ones_square,EuclideanSpace.inner_single_right,
    inv_mul_cancel₀ (by positivity)]
  simp [ones]

theorem vertex_plane (B : ℕ) (i : ι) : vertex B i ∈ plane ι :=
  (plane ι).smul_mem _ (centered_plane i)

theorem centered_inner (i : ι) {x : Row ι} (hx : x ∈ plane ι) :
    ⟪centered i,x⟫_ℝ = x i := by
  rw [plane,Submodule.mem_orthogonal_singleton_iff_inner_right] at hx
  rw [centered,inner_sub_left,real_inner_smul_left,hx,EuclideanSpace.inner_single_left]
  simp

theorem vertex_inner (B : ℕ) (i : ι) {x : Row ι} (hx : x ∈ plane ι) :
    ⟪vertex B i,x⟫_ℝ = Real.sqrt ((Fintype.card ι:ℝ)/B) * x i := by
  rw [vertex,real_inner_smul_left,centered_inner i hx]

theorem centered_gram (i j : ι) :
    ⟪centered i,centered j⟫_ℝ = (if i = j then 1 else 0) - (Fintype.card ι:ℝ)⁻¹ := by
  rw [centered_inner i (centered_plane j)]
  simp [centered,ones]

end BoundaryDomains.Bounds.Anchor
