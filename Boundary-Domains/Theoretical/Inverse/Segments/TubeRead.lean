import Theoretical.Inverse.Segments.PathTrack

/-! # A bound for every external edge at the returned order -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

theorem pull_site (ha : IsProjection A) (he : A*T = T) (hb : ‖T-P‖ ≤ t) :
    ‖P-A*P‖ ≤ t := by
  have hh := (norm_mul_le (1-A) (P-T)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Residual.complement ha).norm_le_one)
  rw [sub_mul,Matrix.one_mul,mul_sub,he,sub_sub_sub_cancel_right,norm_sub_rev P T] at hh
  exact hh.trans hb

theorem pull_edge (ha : IsProjection A) (hb : IsProjection B)
    (hp : IsProjection P) (hq : IsProjection Q)
    (hu : A*U = U) (hv : B*X = X) (h₁ : ‖U-P‖ ≤ budget n z)
    (h₂ : ‖X-Q‖ ≤ budget n z) (he : ‖A*B‖ ≤ z) (hz : 0 ≤ z) :
    ‖P*Q‖ ≤ penalty n*z := by
  have hl := pull_site ha hu h₁
  have hr := pull_site hb hv h₂
  have hm : ‖P-P*A‖ ≤ budget n z := by
    rw [← l2_opNorm_conjTranspose,conjTranspose_sub,conjTranspose_mul,hp.hermitian,
      ha.hermitian]
    exact hl
  have hp' : ‖P*A‖ ≤ 1 := (restricted_norm P ha).trans hp.norm_le_one
  have hn := (norm_mul_le (P*A) (Q-B*Q)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hp')
  have ht : ‖P*A*(B*Q)‖ ≤ z := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc P A B]
    exact (restricted_norm _ hq).trans ((norm_mul_le ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hp.norm_le_one).trans he))
  have hh : P*Q = (P-P*A)*Q+P*A*(Q-B*Q)+P*A*(B*Q) := by
    rw [sub_mul,mul_sub]
    abel
  rw [hh]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) ht).trans
  have hs := (restricted_norm _ hq).trans hm
  unfold budget at hr hs
  rw [penalty]
  linarith only [hs,hn,hr,mul_nonneg (Nat.cast_nonneg n) hz]

end BoundaryDomains.Cubic
