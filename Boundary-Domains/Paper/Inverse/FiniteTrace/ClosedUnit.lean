import Paper.Inverse.FiniteTrace.TraceContinuity

/-! # Closedness of the left contraction ball in the trace metric -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem tangent_two (w : Ultrafilter ℕ) (X Y : Product w) :
    squareTwo (tau w) Y ≤ squareTwo (tau w) X -
      2*(tau w (star Y * (X-Y))).re := by
  have h := positive_trace w (X-Y)
  have he : (tau w (star X * Y)).re = (tau w (star Y * X)).re := by
    have hs := tau_adjoint w (star Y * X)
    rw [star_mul,star_star] at hs
    rw [hs,Complex.star_def,Complex.conj_re]
  rw [star_sub,sub_mul,mul_sub,mul_sub,tau_sub,tau_sub,tau_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,he] at h
  rw [mul_sub,tau_sub,Complex.sub_re,squareTwo,squareTwo]
  linarith

theorem unit_closed {X : ℕ → Product w} {Y : Product w}
    (hx : ∀ i, InBall (tau w) (X i))
    (h : Tendsto (fun i => squareTwo (tau w) (X i-Y)) atTop (𝓝 0)) :
    InBall (tau w) Y := by
  intro A
  have he := trace_vanishes (two_left_limit (star (Y*A)) (two_right_limit A h))
  have h₀ := ((Complex.continuous_re.tendsto 0).comp he).const_mul (2 : ℝ)
  rw [Complex.zero_re,mul_zero] at h₀
  have h₁ := h₀.const_sub (squareTwo (tau w) A)
  rw [sub_zero] at h₁
  apply ge_of_tendsto h₁
  refine Eventually.of_forall fun i => ?_
  have hu := tangent_two w (X i*A) (Y*A)
  rw [← sub_mul] at hu
  exact hu.trans (sub_le_sub (hx i A) le_rfl)

end BoundaryDomains.Tracial
