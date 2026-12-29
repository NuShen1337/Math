import Theoretical.Inverse.MixedMoments.SignCorner
import Theoretical.Inverse.Transfer.Semantics

/-! # Sums of squares in the rank quotient have no cancellation -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d m : ℕ} {D : Tower} {A B X Y : D.Space} {c e : ℂ →+* D.Space}
variable {x y : ℝ} {z : ℂ}

theorem stacked_rank (U V : Square d) : U.rank ≤ (Uᴴ*U + Vᴴ*V).rank := by
  let W : Matrix (Fin d ⊕ Fin d) (Fin d) ℂ :=
    Matrix.of fun a i => Sum.elim (fun j => U j i) (fun j => V j i) a
  have he : Wᴴ * W = Uᴴ*U + Vᴴ*V := by
    ext i j
    simp [W,Matrix.mul_apply,Fintype.sum_sum_type]
  rw [← he,rank_conjTranspose_mul_self]
  exact rank_submatrix_le W Sum.inl id

theorem gram_cancel (h : star A * A + star B * B = 0) : A = 0 := by
  obtain ⟨U,rfl⟩ := reduce_onto D A
  obtain ⟨V,rfl⟩ := reduce_onto D B
  rw [reduce_star,reduce_star,← map_mul,← map_mul,← map_add,reduce_zero] at h
  rw [reduce_zero]
  unfold Tower.null at *
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => by positivity) ?_
  intro i
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (stacked_rank (U i) (V i))) (by positivity)

theorem gram_eq_zero (h : star A * A = 0) : A = 0 := by
  exact gram_cancel (B := 0) (by rw [mul_zero,add_zero,h])

theorem gram_kernel (h : (star A * A + star B * B) * Y = 0) : A*Y = 0 := by
  apply gram_cancel (B := B*Y)
  have hh := congrArg (fun M => star Y * M) h
  simpa only [star_mul,mul_assoc,add_mul,mul_add,mul_zero] using hh

theorem scalar_kernel (c : ℂ →+* D.Space) (hz : z ≠ 0) (h : c z * Y = 0) : Y = 0 := by
  have hv := congrArg (fun a => c z⁻¹ * a) h
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul,mul_zero] at hv

end BoundaryDomains.RankRing
