import Paper.Inverse.ImaginaryTrace.MeanParts
import Paper.Inverse.MixedMoments.PolynomialCharge

/-! # Each rational component test controls the actual finite complex trace -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program Tracial RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ : Type} {d : ℕ} {ε t : ℚ}

theorem imaginary_finite [NeZero d] {N : ℕ} (hN : 0 < N) (hε : 0 < ε)
    (h : Expr ι) {Y : Table (Option ι ⊕ Bool) d} (hy : Feasible .complex Y)
    (hj : Y (.inl none) = Complex.I • (1 : Square d)) :
    ‖((mean (eval (fun i => Y (.inl (some i))) h)).im:ℂ) - (t:ℂ)‖ ≤ (ε:ℝ) +
      (weight (imaginary h) + ‖(t:ℂ)‖ + (ε:ℝ)) *
        ((eval Y (centralTests N t ε h (.inl ()))).rank / (d:ℝ)) := by
  have hl := finite_trace_test (t := t) hN hε (component h true) hy
  rw [mean_component _ hj] at hl
  exact hl

theorem joint_finite [NeZero d] {N : κ → Bool → ℕ} (hN : ∀ k b, 0 < N k b)
    (hε : 0 < ε) (h : κ → Expr ι) (t : κ → Bool → ℚ)
    {Y : Table (JointVars ι κ) d} (hy : Feasible .complex Y)
    (hj : Y imaginaryUnit = Complex.I • (1 : Square d)) (k : κ) (b : Bool) :
    ‖(part (mean (eval (Y ∘ original) (h k))) b:ℂ) - (t k b:ℂ)‖ ≤ (ε:ℝ) +
      (weight (component (h k) b) + ‖(t k b:ℂ)‖ + (ε:ℝ)) *
        ((eval Y (jointTests N t ε h (.inl (k,b)))).rank / (d:ℝ)) := by
  have ht : Feasible .complex (Y ∘ route k b) := fun i => hy (route k b i)
  have hl := finite_trace_test (t := t k b) (hN k b) hε (component (h k) b) ht
  rw [mean_component _ hj] at hl
  rw [jointTests,eval_rename]
  exact hl

end BoundaryDomains.Moment
