import Paper.Inverse.MixedMoments.RankDiagnostic
import Theoretical.Inverse.MixedMoments.MomentExpansion

/-! # A coefficient bound for every finite realization of the rational test -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix Forms Tracial Program

open scoped Matrix Matrix.Norms.L2Operator

variable {ι : Type*} {d N : ℕ} {t ε : ℚ}

theorem finite_trace_test [NeZero d] {F : Coeff} (hN : 0 < N) (hε : 0 < ε)
    (h : Expr ι) {X : Table (ι ⊕ Bool) d} (hX : Feasible F X) :
    ‖mean (eval (X ∘ Sum.inl) h) - (t:ℂ)‖ ≤
      (ε:ℝ) + (weight h + ‖(t:ℂ)‖ + (ε:ℝ)) * ((eval X (test N t ε h)).rank / (d:ℝ)) := by
  have hx : Feasible F (X ∘ Sum.inl) := fun i => hX (.inl i)
  let W : Frame d := ⟨_,(hX (.inr false)).1⟩
  let V : Frame d := ⟨_,(hX (.inr true)).1⟩
  rw [eval_test]
  refine (trace_diagnostic (t:=t) hN hε (eval (X ∘ Sum.inl) h) W V).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add (eval_bound hx h) le_rfl) le_rfl) (by positivity))

end BoundaryDomains.Moment
