import Theoretical.Bounds.LinearSample.CombinedLoss
import Theoretical.Bounds.LocalMaps.ScoreContinuity

/-! # One common word controls all edge losses at the fixed rule -/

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

theorem log_factor (hΔ : 0 < Δ) :
    128*log Δ + 1664+1 ≤ 4000*log (2*(Δ:ℝ)) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  rw [Real.log_mul (by norm_num) (by positivity)]
  have hl := Real.log_nonneg (show (1:ℝ) ≤ Δ by exact_mod_cast hΔ)
  linarith

theorem rule_bound [Nonempty E] (l r : E → V) (q : E → Block ℝ k 1)
    (hm : 0 < m) (hΔ : 0 < Δ) (b : Belief V (Grid m k K)) (x : Word (Grid m k K))
    (hx : m*(∑ e, select l r q b e x * loss (forecast b x (l e))
      (forecast b x (r e)) (q e)) ≤ 128*log Δ+1664) :
    ∀ e, loss (forecast b x (l e)) (forecast b x (r e)) (q e) ≤
      4000*log (2*(Δ:ℝ))/m := by
  let a := fun e => loss (forecast b x (l e)) (forecast b x (r e)) (q e)
  have hcard : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  intro e
  refine (le_div_iff₀ (by positivity : (0:ℝ) < m)).mpr ?_
  have he : m*a e ≤ m*(∑ i, select l r q b i x * a i)+1 := by
    refine (mul_le_mul_iff_right₀ hcard).mp ?_
    have ht := gibbs_peak ((m:ℝ)*Fintype.card E) a e
    change (Fintype.card E : ℝ)*(m*a e) ≤ (Fintype.card E:ℝ)*
      (m*(∑ i, gibbs ((m:ℝ)*Fintype.card E) a i*a i)+1)
    linarith only [ht]
  rw [mul_comm _ (m:ℝ)]
  exact he.trans ((add_le_add_left hx 1).trans (log_factor hΔ))

end BoundaryDomains.Bounds.Local
