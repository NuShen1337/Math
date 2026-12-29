import Theoretical.Bounds.OrientedCut.CornerRoot

/-! # The largest rank whose compressed operator has norm at most the threshold -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset Spectral
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {R : V → Finset V}
  {d Δ : ℕ} {H A B : Square d} {P D : Table V d} {z w : ℝ}

theorem low_add_above (h : H.PosSemidef) (z : ℝ) :
    lowCount h z + above h z = d := by
  simp only [lowCount,above,← not_lt]
  rw [Nat.add_comm,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem cut_card (h : H.PosSemidef) (ha : IsProjection A) (ht : ‖A*H*A‖ ≤ z) :
    A.rank ≤ lowCount h z := by
  let C := CFC.sqrt H
  have hh : Cᴴ = C := (CFC.sqrt_nonneg H).posSemidef.isHermitian.eq
  have hsq : C * C = H := CFC.sqrt_mul_sqrt_self H h.nonneg
  have he : H - C*(1-A)*C = (C*A)*(C*A)ᴴ := by
    rw [conjTranspose_mul,hh,ha.hermitian,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      hsq,sub_sub_cancel,← Matrix.mul_assoc,Matrix.mul_assoc C A A,ha.idem]
  have e : ‖H - C*(1-A)*C‖ ≤ z := by
    rw [he,← star_eq_conjTranspose,CStarRing.norm_self_mul_star,← sq,root_square h.nonneg ha]
    exact ht
  have hc : above h z ≤ (1-A).rank := (high_rank h e).trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  have h1 := low_add_above h z
  have h2 := Residual.complement_rank ha
  omega

theorem low_space (h : H.PosSemidef) (hz : 0 ≤ z) :
    ∃ A : Square d, IsProjection A ∧ A.rank = lowCount h z ∧ ‖A*H*A‖ ≤ z := by
  obtain ⟨L,_,hc,hr⟩ := truncate h hz
  obtain ⟨A,ha,_,he,hk⟩ := Capacity.kernel_projector
    (show Entries .complex L from fun _ _ => by simp [Coeff.admits])
  refine ⟨A,ha,?_,?_⟩
  · have hcard := low_add_above h z
    omega
  have hl : A*H*A = A*(H-L)*A := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc A L,he,Matrix.mul_zero,sub_zero]
  rw [hl]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ha.norm_le_one).trans ?_)
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ha.norm_le_one).trans hc)

end BoundaryDomains.Bounds.Oriented
