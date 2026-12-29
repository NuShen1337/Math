import Paper.Bounds.LocalMaps.LocalEstimate
import Paper.Bounds.LocalMaps.LocalLift

/-! # The two upper bounds for soft metric tests -/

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

theorem two_degrees (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ)
    (hΔ : 0 < Δ) (he : 0 < ε) (he' : ε ≤ 1) (hsoft : ∀ u v, v ∈ G.adj u → G.fixed u v = false) :
    ∃ (m : ℕ) (Z : V → Block ℝ m 1), Worst.MetricFits G X Z ε ∧
      (m:ℝ) ≤ 144002 * min (((Δ:ℝ)+1)*(1+(Φ^2-1)/ε)) (Φ^2*log (2*(Δ:ℝ))/ε^2) := by
  have hc := close_budget hΦ he Δ
  have hs := sample_budget hΦ he he' hΔ
  have hm : ((min (closeHeight Δ Φ ε) (sampleHeight Δ Φ ε):ℕ):ℝ) ≤
      144002 * min (((Δ:ℝ)+1)*(1+(Φ^2-1)/ε)) (Φ^2*log (2*(Δ:ℝ))/ε^2) := by
    rw [Nat.cast_min,mul_min_of_nonneg _ _ (by norm_num)]
    apply le_min
    · refine (min_le_left _ _).trans ?_
      linarith only [hc,Nat.cast_nonneg (α:=ℝ) (closeHeight Δ Φ ε)]
    · refine (min_le_right _ _).trans ?_
      convert! hs using 1
      ring
  rcases le_total (closeHeight Δ Φ ε) (sampleHeight Δ Φ ε) with h|h
  · rw [min_eq_left h] at hm
    obtain ⟨Z,hZ⟩ := close_output hΦ hx he he' hsoft
    exact ⟨_,Z,hZ,hm⟩
  rw [min_eq_right h] at hm
  obtain ⟨Z,hZ⟩ := sampled_output hΦ hx hΔ he he' hsoft
  exact ⟨_,Z,hZ,hm⟩

end BoundaryDomains.Bounds.Local
