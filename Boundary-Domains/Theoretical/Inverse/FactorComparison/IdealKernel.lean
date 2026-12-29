import Theoretical.Inverse.FactorComparison.IncreasingParts
import Theoretical.Inverse.FactorComparison.ClosedParts
import Theoretical.Inverse.FactorComparison.OrthogonalPieces
import Theoretical.Inverse.FactorComparison.NonzeroCut

/-! # A maximal projection annihilated by a left ideal -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {P Q V W X Y : R}

theorem FiniteFactor.kernel_max (F : FiniteFactor τ) (Q : R) :
    ∃ P, IsStarProjection P ∧ (∀ Y, Q*Y*P = 0) ∧
      ∀ W, IsStarProjection W → (∀ Y, Q*Y*W = 0) → P*W = 0 → W = 0 := by
  let M := {T : R | IsStarProjection T ∧ ∀ Y, Q*Y*T = 0}
  have hz : 0 ∈ M := ⟨.zero _,fun _ => mul_zero _⟩
  have hc (Z : ℕ → R) (W : R) (hm : ∀ i, Z i ∈ M) (h : LimitTwo τ Z W) : W ∈ M := by
    refine ⟨h.projection F (fun i => (hm i).1),fun Y => ?_⟩
    exact (h.mul_left F (Q*Y)).eq_of_eventually F (Eventually.of_forall fun i => (hm i).2 Y)
  obtain ⟨P,⟨hp,hk⟩,hm⟩ := F.maximal_part M hz (fun _ h => projection_partial h.1) hc
  refine ⟨P,hp,hk,fun W hw hq ho => ?_⟩
  obtain ⟨hs,he⟩ := projection_join hp hw ho
  have h := hm (P+W) ⟨hs,fun Y => by rw [mul_add,hk,hq,zero_add]⟩ he
  exact add_left_cancel (h.trans (add_zero P).symm)

theorem FiniteFactor.kernel_invariant (F : FiniteFactor τ)
    (hp : IsStarProjection P) (hk : ∀ Y, Q*Y*P = 0)
    (hm : ∀ W, IsStarProjection W → (∀ Y, Q*Y*W = 0) → P*W = 0 → W = 0)
    (X : R) : (1-P)*X*P = 0 := by
  by_contra h
  obtain ⟨Z,hv,hn,_⟩ := F.partial_piece h (mul_one _)
  apply F.nonzero_range hn
  apply hm _ hv.range_proj
  · intro Y
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
      mul_assoc Q Y,mul_assoc Q,hk,zero_mul,zero_mul]
  · rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,hp.mul_one_sub_self]
    simp

omit [Algebra ℂ R] in
theorem central_of_invariant (hp : IsStarProjection P) (h : ∀ X, (1-P)*X*P = 0)
    (Y : R) : P*Y = Y*P := by
  have h1 (X : R) : X*P = P*X*P := by
    have hh := h X
    rwa [sub_mul,one_mul,sub_mul,sub_eq_zero] at hh
  have h2 := congrArg star (h1 (star Y))
  rw [star_mul,star_mul,star_mul,hp.isSelfAdjoint.star_eq,star_star,← mul_assoc] at h2
  exact h2.trans (h1 Y).symm

end BoundaryDomains.Tracial
