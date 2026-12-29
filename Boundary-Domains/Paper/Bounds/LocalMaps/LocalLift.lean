import Paper.Bounds.LocalMaps.LinearMaps
import Theoretical.Bounds.SoftDistance.NearHeight
import Theoretical.Bounds.SoftDistance.DilateLengths

/-! # Simultaneous metric preservation by the local maps -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}
variable [Fintype V] {d s : ℕ} {Φ ε η : ℝ} {G : Worst.Test V s Δ}
  {X : V → Block ℝ d 1}

theorem sampled_output (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ)
    (hΔ : 0 < Δ) (he : 0 < ε) (he' : ε ≤ 1)
    (hsoft : ∀ u v, v ∈ G.adj u → G.fixed u v = false) :
    ∃ Z : V → Block ℝ (sampleHeight Δ Φ ε) 1, Worst.MetricFits G X Z ε := by
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨fun _ => 0,fun u => (h.false u).elim⟩
  | inr h =>
    obtain ⟨o⟩ := h
    let D := fun u => X u-X o
    have hd (u : V) : len (D u) ≤ Φ := by
      by_cases hu : u = o
      · rw [show D u = 0 by rw [hu]; exact sub_self _,len,(energy_zero _).mpr rfl,Real.sqrt_zero]
        linarith
      exact (aspect_length hΦ hx u o hu).2
    obtain ⟨hm,a,ha,hp,hs⟩ := sampled_height hΦ he hΔ
    let y := fun e : Edge G => X e.val.1-X e.val.2
    obtain ⟨T,hT⟩ := local_maps hm hΔ (label_degrees G)
      (fun e => (len (y e))⁻¹ • y e)
      (fun e => normal_direction (aspect_length hΦ hx _ _ (label_ne e)).1)
    refine finish_distances hΦ hx he he' hsoft (fun u => T u*D u) ?_
    intro u v h
    let e : Edge G := ⟨(u,v),label_adj.mpr h⟩
    have hl : D u - D v = X u - X v := sub_sub_sub_cancel_right _ _ _
    rw [← hl]
    refine le_trans (motion_error _ _ ha ?_ ?_ (hd v) ?_) hp
    · rw [hl]
      exact (aspect_length hΦ hx _ _ (label_ne e)).1
    · rw [hl]
      exact (aspect_length hΦ hx _ _ (label_ne e)).2
    rw [hl]
    exact (hT e).trans hs

end BoundaryDomains.Bounds.Local
