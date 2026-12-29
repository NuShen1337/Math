import Theoretical.Bounds.OrientedCut.IncomingCut

/-! # A squared-error bound at the original physical order -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset Spectral
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {R : V → Finset V}
  {d Δ : ℕ} {H A B : Square d} {P D : Table V d} {z w : ℝ}

theorem triple_norm (ha : IsProjection A) (hb : IsProjection B) :
    ‖A*B*A‖ = ‖B*A‖^2 := by
  rw [sq,← l2_opNorm_conjTranspose_mul_self,conjTranspose_mul,ha.hermitian,hb.hermitian,
    ← Matrix.mul_assoc,Matrix.mul_assoc A B B,hb.idem]

theorem incoming_corner {i : V} (hp : IsProjection (P i)) (R : V → Finset V) :
    P i * incoming R P i * P i = ∑ u ∈ R i, P i * P u * P i := by
  rw [incoming,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,hp.idem,sub_self,zero_add,
    Finset.mul_sum,Finset.sum_mul]

theorem from_table (h : Fits .complex E w P)
    (he : ∀ i j, i ∈ R j → E i j ∨ E j i) (hΔ : ∀ i, (R i).card ≤ Δ) (i : V) :
    ‖P i * incoming R P i * P i‖ ≤ (Δ:ℝ)*w^2 := by
  rw [incoming_corner (h.proj i)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ R i, w^2 := by
      apply sum_le_sum
      intro u hu
      rw [triple_norm (h.proj i) (h.proj u)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      rcases he u i hu with huv|huv
      · exact h.edge _ _ huv
      · rw [norm_reverse (h.proj u) (h.proj i)]
        exact h.edge _ _ huv
    _ = ((R i).card : ℝ)*w^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (Δ:ℝ)*w^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ i) (sq_nonneg _)

theorem rank_transfer (h : Fits .complex E w P)
    (he : ∀ i j, i ∈ R j → E i j ∨ E j i) (hΔ : ∀ i, (R i).card ≤ Δ)
    (ht : (Δ:ℝ)*w^2 ≤ z) (i : V) :
    (P i).rank ≤ lowCount (incoming_pos R (fun v => projection_interval (h.proj v)) i) z :=
  cut_card _ (h.proj i) ((from_table h he hΔ i).trans ht)

end BoundaryDomains.Bounds.Oriented
