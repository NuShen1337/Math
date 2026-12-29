import Theoretical.Inverse.GraphScore.Reduced

/-! # Shrinking a trajectory preserves every previous orthogonality -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable (L : J → Row V) (P : Table (Node L) d) (X : Table J d)

theorem cut_projections (hp : Fits .complex (setup L).control 0 P)
    (hx : ∀ j, IsProjection (X j)) (he : ∀ j, P (Wnode L j) * X j = X j) (a : Node L) :
    IsProjection (cutW L P X a) ∧ P a * cutW L P X a = cutW L P X a ∧
      cutW L P X a * P a = cutW L P X a := by
  rcases cut_cases L P X a with h|⟨j,rfl,h⟩
  · rw [h]
    exact ⟨hp.proj a,(hp.proj a).idem,(hp.proj a).idem⟩
  · rw [h]
    have hh := congrArg Matrix.conjTranspose (he j)
    rw [conjTranspose_mul,(hx j).hermitian,(hp.proj _).hermitian] at hh
    exact ⟨hx j,he j,hh⟩

theorem cut_fits (hp : Fits .complex (setup L).control 0 P)
    (hx : ∀ j, IsProjection (X j)) (he : ∀ j, P (Wnode L j) * X j = X j)
    (ht : ∀ j, ‖P (Tnode L j) * X j‖ ≤ z) (hz : 0 ≤ z) :
    Fits .complex (finish L) z (cutW L P X) := by
  have h := cut_projections L P X hp hx he
  refine ⟨fun a => (h a).1,fun _ _ _ => trivial,?_⟩
  rintro a b (hab|⟨j,rfl,rfl⟩)
  · have h0 := norm_le_zero_iff.mp (hp.edge a b hab)
    apply le_trans _ hz
    apply norm_le_zero_iff.mpr
    rw [← (h a).2.2,← (h b).2.1,Matrix.mul_assoc,← Matrix.mul_assoc (P a),h0,
      Matrix.zero_mul,Matrix.mul_zero]
  · rw [cut_t,cut_w]
    exact ht j

end BoundaryDomains.Compiler
