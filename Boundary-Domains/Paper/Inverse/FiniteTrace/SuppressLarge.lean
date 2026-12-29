import Paper.Inverse.FiniteTrace.DominantPart
import Paper.Inverse.FiniteTrace.LeftAction

/-! # Contractions in the trace representation have uniformly bounded lifts -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem hidden_projection (w : Ultrafilter ℕ) (A L : SeqMat)
    (ha : InBall (tau w) (quotient w A)) (hl : ∀ n, ‖L.val n‖ ≤ 1/2)
    (hp : ∀ n, IsProjection ((L*A).val n)) : quotient w (L*A) = 0 := by
  let P := quotient w (L*A)
  have he := (projection_image (P := L*A) w hp).2
  have h := left_lift w L hl (quotient w A*P)
  rw [← mul_assoc,← map_mul,show quotient w (L*A)*P = P from he] at h
  apply (faithful w P).mp
  have hn : 0 ≤ squareTwo (tau w) P := positive_trace _ _
  change squareTwo (tau w) P = 0
  linarith [ha P]

theorem unit_lift (w : Ultrafilter ℕ) {X : Product w} (hx : InBall (tau w) X) :
    ∃ A : SeqMat, quotient w A = X ∧ ∀ n, ‖A.val n‖ ≤ 2 := by
  obtain ⟨A,rfl⟩ := quotient_onto _ X
  obtain ⟨L,P,hl,hu,hp,hr,hq⟩ := cut_lifts A
  have hz := equal_rank_zero w hu hp hr (hidden_projection w A L hx hl hu)
  exact ⟨A*(1-P),by rw [map_mul,map_sub,map_one,hz,sub_zero,mul_one],hq⟩

end BoundaryDomains.Tracial
