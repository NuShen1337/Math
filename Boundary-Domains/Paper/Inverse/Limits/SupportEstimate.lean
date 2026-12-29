import Paper.Inverse.Limits.TraceNorm
import Theoretical.Inverse.Orders.BlockCounts
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Testing minimality of a right support before taking any limits -/

noncomputable section
namespace BoundaryDomains.Program

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {V J : Type*} {d : ℕ} {z t : ℝ} {A P Q R : Square d}

open Unitary

theorem right_high (A : Square d) (ht : 0 < t) :
    ∃ L : Square d, ‖L‖*t ≤ 1 ∧ IsProjection (L*A) ∧
      (L*A).rank = badCount A t := by
  obtain ⟨U,hu⟩ := diagonalized A
  obtain ⟨L,hl,hp,hr⟩ := threshold_inverse _ _ hu ht.le
  let C := conjStarAlgAut ℂ (Square d) U
  have h : C (L * (A * U.val)) = U.val * L * A := by
    unfold C
    rw [conjStarAlgAut_apply,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
      U.property.2,Matrix.mul_one,Matrix.mul_assoc]
  have hq : IsProjection (C (L * (A * U.val))) := by
    constructor
    · rw [← star_eq_conjTranspose,← map_star,star_eq_conjTranspose,hp.hermitian]
    · rw [← map_mul,hp.idem]
  refine ⟨U.val*L,?_,h ▸ hq,?_⟩
  · rw [CStarRing.norm_coe_unitary_mul]
    exact hl.le
  rw [← h]
  have he := hq.trace_eq_rank
  unfold C at he
  rw [conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,Matrix.one_mul,
    hp.trace_eq_rank] at he
  exact (Nat.cast_injective (R:=ℂ) he.symm).trans hr

theorem high_miss {X : Square d} (ht : 0 < t) (h : ‖X‖*t ≤ 1) (P : Square d) :
    t^2 * hsSquare (X * (A * (1-P))) ≤ hsSquare (A * (1-P)) := by
  apply (mul_le_mul_of_nonneg_left (hs_left _ _) (sq_nonneg _)).trans
  rw [← mul_assoc,← mul_pow,mul_comm t]
  exact mul_le_of_le_one_left (hs_nonneg _)
    (by nlinarith [mul_nonneg (norm_nonneg X) ht.le])

theorem miss_swap (hp : IsProjection P) (hr : IsProjection R) :
    hsSquare (P*(1-R)) = (P.rank:ℝ)/d - (R.rank:ℝ)/d + hsSquare (R*(1-P)) := by
  rw [hsSquare,hsSquare,trace_cross hp (Residual.complement hr),
    trace_cross hr (Residual.complement hp),Matrix.mul_sub,Matrix.mul_sub,
    Matrix.mul_one,Matrix.mul_one,trace_sub,trace_sub,hp.trace_eq_rank,hr.trace_eq_rank,
    trace_mul_comm P R,Complex.sub_re,Complex.sub_re,Complex.natCast_re,Complex.natCast_re,
    sub_div,sub_div]
  ring

theorem miss_cut (hp : IsProjection P) (hq : IsProjection Q) (R : Square d) :
    hsSquare (P*(1-Q)) ≤ 2*hsSquare (P*(1-R)) + 2*hsSquare (R*(1-Q)) := by
  have he : P*(1-Q) = P*(1-R)*(1-Q) + P*(R*(1-Q)) := by
    rw [← Matrix.mul_assoc P R,← Matrix.add_mul,← Matrix.mul_add,sub_add_cancel,Matrix.mul_one]
  rw [he]
  exact (hs_sum_le _ _).trans (add_le_add (mul_le_mul_of_nonneg_left
    (hs_right_le (Residual.complement hq).norm_le_one) (by norm_num))
    (mul_le_mul_of_nonneg_left (hs_left_le hp.norm_le_one) (by norm_num)))

theorem support_comparison (A : Square d) (hp : IsProjection P) (hq : IsProjection Q)
    (ht : 0 < t) :
    t^2 * hsSquare (P*(1-Q)) ≤
      2*(t^2*((P.rank:ℝ)/d - (badCount A t:ℝ)/d) +
        hsSquare (A*(1-P)) + hsSquare (A*(1-Q))) := by
  obtain ⟨L,hl,hr,he⟩ := right_high A ht
  have h := mul_le_mul_of_nonneg_left (miss_cut hp hq (L*A)) (sq_nonneg t)
  rw [miss_swap hp hr,he,Matrix.mul_assoc L A,Matrix.mul_assoc L A] at h
  linarith [high_miss (A:=A) ht hl P,high_miss (A:=A) ht hl Q]

theorem subspace_cost (A : Square d) (hp : IsProjection P) (ht : 0 < t) :
    t^2*((badCount A t:ℝ)/d) ≤ t^2*((P.rank:ℝ)/d) + hsSquare (A*(1-P)) := by
  obtain ⟨L,hl,hr,he⟩ := right_high A ht
  have h := mul_nonneg (sq_nonneg t) (hs_nonneg (P * (1-L*A)))
  rw [miss_swap hp hr,he,Matrix.mul_assoc L A] at h
  linarith [high_miss (A:=A) ht hl P]

theorem product_charge (A B : Square d) (hp : IsProjection P) (ht : 0 < t)
    {c : ℝ} (hc : ‖B‖ ≤ c) :
    t^2 * hsSquare (P*B) ≤
      2*c^2 * (t^2*((P.rank:ℝ)/d) + hsSquare (A*(1-P)) - t^2*((badCount A t:ℝ)/d)) +
      2*hsSquare (A*B) := by
  obtain ⟨L,hl,hr,he⟩ := right_high A ht
  have h₁ : t^2 * hsSquare (P*(1-L*A)) ≤
      t^2*((P.rank:ℝ)/d) + hsSquare (A*(1-P)) - t^2*((badCount A t:ℝ)/d) := by
    rw [miss_swap hp hr,he,Matrix.mul_assoc L A]
    linarith [high_miss (A:=A) ht hl P]
  have h₂ : t^2 * hsSquare (P * (L*A*B)) ≤ hsSquare (A*B) := by
    rw [Matrix.mul_assoc L A]
    apply (mul_le_mul_of_nonneg_left (hs_left_le hp.norm_le_one) (sq_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left (hs_left _ _) (sq_nonneg _)).trans
    rw [← mul_assoc,← mul_pow,mul_comm t]
    exact mul_le_of_le_one_left (hs_nonneg _)
      (by nlinarith [mul_nonneg (norm_nonneg L) ht.le])
  have h₃ : hsSquare (P*(1-L*A)*B) ≤ c^2 * hsSquare (P*(1-L*A)) :=
    (hs_right _ _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg B) hc _) (hs_nonneg _))
  have e : P*B = P*(1-L*A)*B + P*(L*A*B) := by
    rw [← Matrix.mul_assoc P (L*A),← Matrix.add_mul,← Matrix.mul_add,sub_add_cancel,Matrix.mul_one]
  have h₄ := hs_sum_le (P*(1-L*A)*B) (P*(L*A*B))
  rw [← e] at h₄
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg c),h₂,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg t),mul_le_mul_of_nonneg_left h₄ (sq_nonneg t)]

end BoundaryDomains.Program
