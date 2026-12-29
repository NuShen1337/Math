import Theoretical.Inverse.Separable.TestLaw

/-! # Centrality in the closure implies centrality in the ambient factor -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem transfer_center (F : FiniteFactor τ) (H : TraceCore τ S)
    (hx : Nearby τ S X) (ht : ∀ Z ∈ S, X*Z=Z*X) :
    X = algebraMap ℂ R (τ X) := by
  apply F.center
  intro Y
  obtain ⟨c,hc,hy⟩ := F.rescale Y
  have h (Z : R) (hz : Z ∈ S) (_ : InBall τ Z) : excess τ false X Z ≤ 0 := by
    change lengthTwo τ (X*Z-Z*X)-0 ≤ 0
    rw [ht _ hz,sub_self,(F.length_zero _).mpr rfl,sub_zero]
  have he := test_transfer F H hx false h _ hy
  change lengthTwo τ (X*(c • Y)-(c • Y)*X)-0 ≤ 0 at he
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,F.length_scale,sub_zero] at he
  have hh := nonpos_of_mul_nonpos_right he (norm_pos_iff.mpr hc)
  exact sub_eq_zero.mp ((F.length_zero _).mp (le_antisymm hh (nonneg_length _ _)))

end BoundaryDomains.Tracial
