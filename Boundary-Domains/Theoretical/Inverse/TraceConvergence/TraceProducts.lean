import Theoretical.Inverse.TraceConvergence.TraceConvergence

/-! # Continuity of multiplication on bounded sets -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {X Y : ℕ → R} {A B : R}

theorem LimitTwo.mul_left (h : LimitTwo τ X A) (F : FiniteFactor τ) (B : R) :
    LimitTwo τ (fun i => B*X i) (B*A) := by
  have ht := Tendsto.const_mul (leftNorm τ B) h
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => nonneg_length _ _) (fun i => ?_) ht
  rw [← mul_sub]
  exact F.leftNorm_bound _ _

theorem LimitTwo.mul_right (h : LimitTwo τ X A) (F : FiniteFactor τ) (B : R) :
    LimitTwo τ (fun i => X i*B) (A*B) := by
  simpa only [star_mul,star_star] using ((h.adjoint F).mul_left F (star B)).adjoint F

theorem LimitTwo.mul (h : LimitTwo τ X A) (F : FiniteFactor τ) (g : LimitTwo τ Y B)
    (hb : ∀ i, InBall τ (X i)) : LimitTwo τ (fun i => X i * Y i) (A*B) := by
  have ht := Tendsto.add g (h.mul_right F B)
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => nonneg_length _ _) (fun i => ?_) ht
  apply (F.through _ (X i * B) _).trans
  rw [← mul_sub]
  exact add_le_add (F.left_ball (hb i) _) le_rfl

theorem LimitTwo.bound (h : LimitTwo τ X A) (F : FiniteFactor τ) {r : ℝ}
    (hr : 0 ≤ r) (hb : ∀ᶠ i in atTop, leftNorm τ (X i) ≤ r) : leftNorm τ A ≤ r := by
  apply F.leftNorm_le _ hr
  intro Y
  apply le_of_tendsto ((h.mul_right F Y).length F)
  filter_upwards [hb] with i hi
  exact (F.leftNorm_bound _ _).trans (mul_le_mul_of_nonneg_right hi (nonneg_length τ Y))

theorem LimitTwo.trace (h : LimitTwo τ X A) (F : FiniteFactor τ) :
    Tendsto (fun i => (τ (X i)).re) atTop (𝓝 (τ A).re) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  have hm (B : R) : (τ B).re ≤ lengthTwo τ B := by
    simpa [pairing,F.length_one] using F.pair_bound 1 B
  rw [Real.dist_eq,abs_le]
  have hx := hm (X i-A)
  have ha := hm (A-X i)
  rw [F.trace_sub,Complex.sub_re] at hx
  rw [F.trace_sub,Complex.sub_re,F.length_diff] at ha
  exact ⟨by linarith,hx⟩

theorem FiniteFactor.length_cauchy (F : FiniteFactor τ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, lengthTwo τ (X i-X j) < ε) :
    TwoCauchy τ X := by
  intro ε he
  obtain ⟨N,hN⟩ := h _ (Real.sqrt_pos.mpr he)
  refine ⟨N,fun i hi j hj => ?_⟩
  rw [← F.length_sq]
  exact (pow_lt_pow_left₀ (hN i hi j hj) (nonneg_length _ _) (by decide : 2 ≠ 0)).trans_eq
    (Real.sq_sqrt he.le)

end BoundaryDomains.Tracial
