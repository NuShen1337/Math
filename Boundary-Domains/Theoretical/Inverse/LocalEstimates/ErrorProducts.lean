import Theoretical.Inverse.LocalEstimates.BasicErrors

/-! # Invariance under adjoints and contractions -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n p q l k r : ℕ} {z : ℝ} {a : Allowance}
    {X Y Z : Block ℂ m n} {U V : Block ℂ n p}

theorem small.adj (h : small a k X) : small a k Xᴴ := by
  cases ha : a.method <;> simp only [small,ha] at h ⊢
  · obtain ⟨R,hR,hr⟩ := h
    exact ⟨Rᴴ,by rwa [← conjTranspose_sub,l2_opNorm_conjTranspose],
      by rwa [rank_conjTranspose]⟩
  · rwa [hs_adjoint]

theorem small.left {A : Block ℂ p m} (h : small a k X) (ha : ‖A‖ ≤ 1) :
    small a k (A*X) := by
  cases hc : a.method <;> simp only [small,hc] at h ⊢
  · obtain ⟨R,hR,hr⟩ := h
    refine ⟨A*R,?_,(Nat.cast_le.mpr (rank_mul_le_right _ _)).trans hr⟩
    rw [← Matrix.mul_sub]
    exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hR)
  · exact (hs_mul A ha _).trans h

theorem small.right (h : small a k X) (hu : ‖U‖ ≤ 1) : small a k (X*U) := by
  have ht := (h.adj.left (show ‖Uᴴ‖ ≤ 1 from by rwa [l2_opNorm_conjTranspose])).adj
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using ht

theorem Near.adj (h : Near a k X Y) : Near a k Xᴴ Yᴴ := by
  rw [Near,← conjTranspose_sub]
  exact small.adj h

theorem Near.left {A : Block ℂ p m} (h : Near a k X Y) (ha : ‖A‖ ≤ 1) :
    Near a k (A*X) (A*Y) := by
  rw [Near,← Matrix.mul_sub]
  exact small.left h ha

theorem Near.right (h : Near a k X Y) (hu : ‖U‖ ≤ 1) :
    Near a k (X*U) (Y*U) := by
  rw [Near,← Matrix.sub_mul]
  exact small.right h hu

theorem Near.mul (h : Near a k X Y) (h' : Near a l U V) (hu : ‖U‖ ≤ 1)
    (hy : ‖Y‖ ≤ 1) : Near a (k+l) (X*U) (Y*V) := by
  simpa only [Near,sub_add_sub_cancel] using small.add (h.right hu) (h'.left hy)

end BoundaryDomains.Gauge
