import Theoretical.Inverse.PredualNorm.UnitalBound

/-! # The predual norm of a positive translation equals its trace -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
theorem TracePairing.paired_real (P : TracePairing τ E) (X Y : R) :
    2*(τ (star X*Y)).re ≤ squareTwo τ X + squareTwo τ Y := by
  have he : (τ (star Y * X)).re = (τ (star X * Y)).re := by
    rw [← show star (star X*Y) = star Y * X by rw [star_mul,star_star],P.adjoint]
    rfl
  have h := P.nonneg (X-Y)
  rw [squareTwo,star_sub,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,he] at h
  unfold squareTwo
  linarith

variable [PartialOrder R] [StarOrderedRing R]

theorem TracePairing.positive_upper (P : TracePairing τ E) (hx : 0 ≤ X) (hy : ‖Y‖ ≤ 1) :
    (τ (X*Y)).re ≤ (τ X).re := by
  let B := CFC.sqrt X
  have hs : star B = B := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg X)).star_eq
  have h : B*B = X := CFC.sqrt_mul_sqrt_self X hx
  have he : τ (star B * (Y*B)) = τ (X*Y) := by
    rw [hs,← mul_assoc,P.cyclic,← mul_assoc,h]
  have hu := P.paired_real B (Y*B)
  rw [he] at hu
  have ht : squareTwo τ B = (τ X).re := by rw [squareTwo,hs,h]
  linarith [P.ball hy B]

theorem TracePairing.positive_norm (P : TracePairing τ E) (hx : 0 ≤ X) :
    ‖P.represent X‖ = (τ X).re := by
  obtain ⟨Y,hy,he⟩ := P.norming X
  have hu := P.positive_upper hx hy
  rw [he,Complex.ofReal_re] at hu
  have h := P.dual_bound X 1
  have h1 : (1:R) ≠ 0 := by
    intro hn
    have ht := P.normalized
    rw [hn,map_zero] at ht
    exact zero_ne_one ht
  let _ : Nontrivial R := ⟨1,0,h1⟩
  rw [mul_one,norm_one,one_mul] at h
  exact le_antisymm hu ((Complex.re_le_norm _).trans h)

end BoundaryDomains.Tracial
