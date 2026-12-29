import Statement.Inverse.TraceConvergence.TraceLimits
import Theoretical.Inverse.FactorNorm.LeftActionLaws

/-! # Trace limits, uniqueness, and continuity of the length -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {X Y : ℕ → R} {A B : R}

theorem FiniteFactor.ball_limit (F : FiniteFactor τ) (hb : ∀ n, InBall τ (X n))
    (hc : TwoCauchy τ X) : ∃ A, InBall τ A ∧ LimitTwo τ X A := by
  obtain ⟨A,hA,h⟩ := F.complete X hb hc
  exact ⟨A,hA,by simpa [LimitTwo,lengthTwo] using h.sqrt⟩

theorem FiniteFactor.limit_const (F : FiniteFactor τ) (A : R) :
    LimitTwo τ (fun _ => A) A := by
  simp [LimitTwo,(F.length_zero 0).mpr rfl]

theorem FiniteFactor.limit_single (F : FiniteFactor τ) (h : LimitTwo τ X A)
    (g : LimitTwo τ X B) : A = B := by
  have ht : Tendsto (fun i => lengthTwo τ (X i-A) + lengthTwo τ (X i-B)) atTop (𝓝 0) := by
    simpa using Tendsto.add h g
  have hb : lengthTwo τ (A-B) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards with i
    rw [F.length_diff (X i) A]
    exact F.through _ _ _
  exact sub_eq_zero.mp ((F.length_zero _).mp (le_antisymm hb (nonneg_length _ _)))

theorem LimitTwo.length (h : LimitTwo τ X A) (F : FiniteFactor τ) :
    Tendsto (fun i => lengthTwo τ (X i)) atTop (𝓝 (lengthTwo τ A)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  rw [Real.dist_eq,abs_le]
  have hx := F.length_add (X i - A) A
  have ha := F.length_add (A - X i) (X i)
  rw [sub_add_cancel,F.length_diff] at ha
  rw [sub_add_cancel] at hx
  constructor <;> linarith

theorem LimitTwo.square (h : LimitTwo τ X A) (F : FiniteFactor τ) :
    Tendsto (fun i => squareTwo τ (X i)) atTop (𝓝 (squareTwo τ A)) := by
  simpa only [F.length_sq] using (h.length F).pow 2

theorem LimitTwo.eq_of_eventually (h : LimitTwo τ X A) (F : FiniteFactor τ)
    (he : ∀ᶠ i in atTop, X i = B) : A = B := by
  refine F.limit_single h ?_
  exact Tendsto.congr' (he.mono fun i hi => by simp only [hi]) (F.limit_const B)

theorem LimitTwo.adjoint (h : LimitTwo τ X A) (F : FiniteFactor τ) :
    LimitTwo τ (fun i => star (X i)) (star A) := by
  simpa only [LimitTwo,← star_sub,F.length_star] using h

theorem LimitTwo.scale (h : LimitTwo τ X A) (F : FiniteFactor τ) (c : ℂ) :
    LimitTwo τ (fun i => c • X i) (c • A) := by
  simpa only [LimitTwo,← smul_sub,F.length_scale,mul_zero] using Tendsto.const_mul ‖c‖ h

theorem LimitTwo.add (h : LimitTwo τ X A) (F : FiniteFactor τ) (g : LimitTwo τ Y B) :
    LimitTwo τ (fun i => X i+Y i) (A+B) := by
  have ht := Tendsto.add h g
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => nonneg_length _ _) (fun i => ?_) ht
  rw [add_sub_add_comm]
  exact F.length_add _ _

theorem LimitTwo.sub (h : LimitTwo τ X A) (F : FiniteFactor τ) (g : LimitTwo τ Y B) :
    LimitTwo τ (fun i => X i-Y i) (A-B) := by
  have ht := Tendsto.add h g
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => nonneg_length _ _) (fun i => ?_) ht
  rw [sub_sub_sub_comm]
  exact F.length_sub _ _

end BoundaryDomains.Tracial
