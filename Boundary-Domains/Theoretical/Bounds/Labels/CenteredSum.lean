import Theoretical.Bounds.Labels.CenteredBasis

/-! # The vertex family is a regular unit simplex with centroid zero -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {ι : Type} [Fintype ι]

theorem sum_centered (ι : Type) [Fintype ι] : ∑ i : ι, centered i = 0 := by
  ext j
  have h : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  simp [centered,ones,Finset.sum_sub_distrib,
    mul_inv_cancel₀ (by positivity : (Fintype.card ι:ℝ) ≠ 0)]

theorem sum_vertex (ι : Type) [Fintype ι] (B : ℕ) : ∑ i : ι, vertex B i = 0 := by
  rw [show (∑ i : ι, vertex B i) =
    Real.sqrt ((Fintype.card ι:ℝ)/B) • ∑ i : ι, centered i by rw [Finset.smul_sum];rfl,
    sum_centered,smul_zero]

theorem vertex_gram (hB : 0 < B) (hn : Fintype.card ι = B+1) (i j : ι) :
    ⟪vertex B i,vertex B j⟫_ℝ = if i=j then 1 else -1/(B:ℝ) := by
  rw [vertex,vertex,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    Real.mul_self_sqrt (by positivity),centered_gram,hn,Nat.cast_add,Nat.cast_one]
  split <;> field_simp <;> ring

theorem vertex_unit (hB : 0 < B) (hn : Fintype.card ι = B+1) (i : ι) :
    ‖vertex B i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,vertex_gram hB hn]
  simp

end BoundaryDomains.Bounds.Anchor
