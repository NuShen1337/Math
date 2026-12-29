import Theoretical.Bounds.LocalMaps.RuleAccuracy

/-! # Linear maps adapted simultaneously to the tested directions -/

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

theorem local_maps [Fintype V] (hm : 0 < m) (hΔ : 0 < Δ)
    (hd : degreeLimit l r Δ) (q : E → Block ℝ k 1) (hq : ∀ e, energy (q e) = 1) :
    ∃ T : V → Block ℝ m k, ∀ e, loss (T (l e)) (T (r e)) (q e) ≤
      4000*Real.log (2*(Δ:ℝ))/m := by
  cases isEmpty_or_nonempty E with
  | inl h => exact ⟨fun _ => 0,fun e => (h.false e).elim⟩
  | inr h =>
    obtain ⟨b,hb⟩ := fixed_rule l r q m (Fintype.card E)
    let W := select l r q b
    have hW (e : E) (x : Word (Grid m k (Fintype.card E))) : 0 < W e x := by
      exact gibbs_positive _ _ e
    have hn (x : Word (Grid m k (Fintype.card E))) : ∑ e, W e x = 1 := by
      exact gibbs_total _ _
    obtain ⟨x,hx⟩ := small_sample hm rfl hd hΔ q hq hW hn
    refine ⟨forecast b x,rule_bound l r q hm hΔ b x ?_⟩
    simp only [hb]
    exact hx

end BoundaryDomains.Bounds.Local
