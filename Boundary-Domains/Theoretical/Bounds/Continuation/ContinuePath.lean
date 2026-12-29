import Theoretical.Bounds.Continuation.JoinDerivative
import Theoretical.Bounds.Continuation.UniformStep

/-! # Global continuation in a compact invariant set -/

noncomputable section
namespace BoundaryDomains.Bounds.Continuation

open Metric Filter Set
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f : X → X} {K : Set X} {a b t h : ℝ} {x : X}

theorem compact_solution [CompleteSpace X] (hf : ContDiff ℝ 1 f) (hc : IsCompact K)
    (hinv : ∀ γ : ℝ → X, ∀ a : ℝ, 0 ≤ a → γ 0 ∈ K →
      (∀ s ∈ Icc 0 a, HasDerivAt γ (f (γ s)) s) → γ a ∈ K) (hx : x ∈ K) :
    ∃ γ : ℝ → X, γ 0 = x ∧ (∀ t ≥ 0, HasDerivAt γ (f (γ t)) t) ∧
      ∀ t ≥ 0, γ t ∈ K := by
  obtain ⟨h,hh,hs⟩ := uniform_step hf hc
  choose α ha hd using fun y : K => hs y y.property
  have hm (y : K) : α y h ∈ K := hinv _ h hh.le (by rw [ha];exact y.property) (hd y)
  let step : K → K := fun y => ⟨α y h,hm y⟩
  let points : ℕ → K := fun n => step^[n] ⟨x,hx⟩
  let β : ℕ → ℝ → X := fun n => α (points n)
  have he (n) : β n h = β (n+1) 0 := by
    unfold β
    rw [ha]
    unfold points
    rw [Function.iterate_succ_apply']
  have hi : walk h β 0 = x := by
    rw [walk_start hh β hh]
    exact ha (points 0)
  have hw (t : ℝ) (ht : 0 ≤ t) := walk_derivative hh he (fun n => hd (points n)) ht
  refine ⟨walk h β,hi,hw,fun t ht => hinv _ t ht (hi.symm ▸ hx) ?_⟩
  exact fun s hs => hw s hs.1

end BoundaryDomains.Bounds.Continuation
