import Statement.Bounds.Continuation.ClockField
import Theoretical.Bounds.Continuation.JoinDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Theoretical.Bounds.Flow.UnitarySet

/-! # Concatenating nonautonomous trajectories with the correct time coordinate -/

noncomputable section
namespace BoundaryDomains.Bounds.Continuation

open Metric Filter Set
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f : X → X} {K : Set X} {a b t h : ℝ} {x : X}

theorem unlimited (hh : 0 < h)
    (hs : ∀ x : X, ∃ γ : ℝ → X, γ 0 = x ∧ ∀ t ∈ Icc 0 h, HasDerivAt γ (f (γ t)) t)
    (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ∀ t ≥ 0, HasDerivAt γ (f (γ t)) t := by
  choose α ha hd using hs
  let step := fun y => α y h
  let points := fun n : ℕ => step^[n] x
  let β := fun n => α (points n)
  have he (n) : β n h = β (n+1) 0 := by
    unfold β
    rw [ha]
    unfold points
    rw [Function.iterate_succ_apply']
  exact ⟨walk h β,(walk_start hh β hh).trans (ha (points 0)),
    fun _ ht => walk_derivative hh he (fun n => hd (points n)) ht⟩

theorem timed_curve {A : ℝ → X → X} (hh : 0 < h)
    (hs : ∀ s : ℝ, ∀ x : X, ∃ γ : ℝ → X, γ 0 = x ∧
      ∀ t ∈ Icc 0 h, HasDerivAt γ (A (s+t) (γ t)) t) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ∀ t ≥ 0, HasDerivAt γ (A t (γ t)) t := by
  have he (p : ℝ × X) : ∃ γ : ℝ → ℝ × X, γ 0 = p ∧
      ∀ t ∈ Icc 0 h, HasDerivAt γ (timed A (γ t)) t := by
    obtain ⟨α,h0,hd⟩ := hs p.1 p.2
    refine ⟨fun t => (p.1+t,α t),by simp [h0],fun t ht => ?_⟩
    exact ((hasDerivAt_id' t).const_add p.1).prodMk (hd t ht)
  obtain ⟨γ,h0,hd⟩ := unlimited hh he (0,x)
  refine ⟨fun t => (γ t).2,congrArg Prod.snd h0,fun t ht => ?_⟩
  have ht' : (γ t).1 = t := by
    have hc := Flow.initially_constant (g := fun s => (γ s).1 - s) ht
      (fun s hs => by
        have h₁ : HasDerivAt (fun y => (γ y).1) 1 s :=
          (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.comp_hasDerivAt s (hd s hs.1)
        have h₂ := HasDerivAt.sub h₁ (hasDerivAt_id' s)
        rw [sub_self] at h₂
        exact h₂)
    simpa [h0,sub_eq_zero] using hc
  have hb : HasDerivAt (fun y => (γ y).2) (A (γ t).1 (γ t).2) t :=
    (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  rw [ht'] at hb
  exact hb

end BoundaryDomains.Bounds.Continuation
