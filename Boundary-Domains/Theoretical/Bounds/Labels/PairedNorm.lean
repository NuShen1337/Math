import Theoretical.Bounds.Labels.PairLabels

/-! # Normalization and mutual inner products of paired sign words -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

theorem tag_plane (p : Fin χ × Bool) (x : Word L) : tag p x ∈ plane (Coord χ L) := by
  rw [plane,Submodule.mem_orthogonal_singleton_iff_inner_right,tag,real_inner_smul_right,
    pattern_zero,mul_zero]

theorem tag_prod (p q : Fin χ × Bool) (x y : Word L) :
    ⟪tag p x,tag q y⟫_ℝ = if p = q then correlation x y / L else 0 := by
  rw [tag,tag,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← mul_inv,
    Real.mul_self_sqrt (by positivity),pattern_prod]
  by_cases he : p = q
  · simp only [he,ite_true]
    rw [mul_inv,div_eq_mul_inv]
    ring
  simp [he]

theorem tag_norm (hL : 0 < L) (p : Fin χ × Bool) (x : Word L) :
    ‖tag p x‖ = 1 := by
  have he : correlation x x = L := by simp [correlation,← sq,sign_sq]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,tag_prod,he]
  simp [hL.ne']

theorem pattern_abs (p : Fin χ × Bool) (x : Word L) (i : Coord χ L) :
    |pattern p x i| ≤ 1 := by
  by_cases he : i.1 = p <;> simp [pattern,he,abs_mul,sign_abs]

end BoundaryDomains.Bounds.Anchor
