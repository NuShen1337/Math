import Theoretical.Bounds.SharpLoss.SharpBudget
import Theoretical.Bounds.LocalMaps.RuleAccuracy

/-! # A single family of maps with both explicit loss estimates -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Real
open scoped Matrix Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] {w p : (A → Bool) → ℝ} {m k K Δ : ℕ}
variable {V E : Type} [Fintype E] {l r : E → V} {W : E → Weight A}

theorem simultaneous_loss [Fintype V] (hm : 0 < m) (hΔ : 0 < Δ)
    (hd : degreeLimit l r Δ) (q : E → Block ℝ k 1) (hq : ∀ e, energy (q e) = 1) :
    ∃ T : V → Block ℝ m k, ∀ e, loss (T (l e)) (T (r e)) (q e) ≤ (32*log Δ+1473)/m ∧
      loss (T (l e)) (T (r e)) (q e) ≤ (48*log Δ+2329)/m ∧
      loss (T (l e)) (T (r e)) (q e) ≤ 4000*log (2*(Δ:ℝ))/m := by
  cases isEmpty_or_nonempty E with
  | inl h => exact ⟨fun _ => 0,fun e => (h.false e).elim⟩
  | inr h =>
    obtain ⟨b,hb⟩ := fixed_rule l r q m (Fintype.card E)
    let W := select l r q b
    have hW (e : E) (x : Word (Grid m k (Fintype.card E))) : 0 < W e x :=
      gibbs_positive _ _ e
    have hn (x : Word (Grid m k (Fintype.card E))) : ∑ e, W e x = 1 := gibbs_total _ _
    have ht := expected_loss hm rfl hd hΔ q hq hW hn
    rw [mass_sum hn] at ht
    obtain ⟨x,hx⟩ := word_count (Grid m k (Fintype.card E)) _ W ht
    let a := fun e => loss (forecast b x (l e)) (forecast b x (r e)) (q e)
    have hv : m*(∑ i, W i x * a i) ≤ 32*log Δ+1472 := by
      unfold a
      simp only [hb]
      exact hx
    refine ⟨forecast b x,fun e => ?_⟩
    have hh : (0:ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    have he : m*a e ≤ m*(∑ i, W i x*a i)+1 := by
      refine (mul_le_mul_iff_right₀ hh).mp ?_
      have hz := gibbs_peak ((m:ℝ)*Fintype.card E) a e
      change (Fintype.card E : ℝ)*(m*a e) ≤ (Fintype.card E:ℝ)*
        (m*(∑ i, gibbs ((m:ℝ)*Fintype.card E) a i*a i)+1)
      linarith only [hz]
    have hl := log_natCast_nonneg Δ
    change a e ≤ _ ∧ a e ≤ _ ∧ a e ≤ _
    simp only [le_div_iff₀ (show 0 < (m:ℝ) by positivity)]
    constructor
    · linarith only [he,hv]
    constructor
    · linarith only [he,hv,hl]
    linarith only [he,hv,hl,log_factor hΔ]

end BoundaryDomains.Bounds.Local
