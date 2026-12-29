import Theoretical.Bounds.LinearSample.EndpointMass

/-! # Entropy costs of one endpoint and of a completely unknown edge -/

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

theorem log_payment (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) :
    -(u*log (u/v)) ≤ u*log t + v/t - u := by
  have h := log_le_sub_one_of_pos (show 0 < v/t/u by positivity)
  rw [Real.log_div (by positivity) hu.ne',Real.log_div hv.ne' ht.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hu.le
  rw [mul_sub u _ (1:ℝ),mul_div_cancel₀ _ hu.ne'] at hh
  rw [Real.log_div hu.ne' hv.ne']
  linarith

theorem excess_cap (hw : ∀ z, 0 < w z) (hp : ∀ z, 0 < p z) (hw' : ∀ x, w x ≤ p x)
    (ht : 0 < t) : excess w p ≤ mass w*log t + mass p/t - mass w := by
  refine le_trans ?_ (log_payment (positive_mass hw) (positive_mass hp) ht)
  have he : moment w (fun x => log (w x / p x)) ≤ 0 := by
    exact sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (hw x).le
      (Real.log_nonpos (div_nonneg (hw x).le (hp x).le) ((div_le_one (hp x)).mpr (hw' x)))
  unfold excess
  linarith

theorem incident_budget (hW : ∀ e x, 0 < W e x) (hn : ∀ x, ∑ e, W e x = 1)
    (hj : ∀ e, j e = l e ∨ j e = r e)
    (hd : ∀ v, (univ.filter fun e => j e = v).card ≤ Δ) (hΔ : 0 < Δ) :
    (∑ e, excess (W e) (weightsAt l r W (j e))) ≤
      Fintype.card (Word A) * (log Δ + 2) := by
  have ht : (0:ℝ) < Δ := by positivity
  have hb : (∑ e, mass (weightsAt l r W (j e))) ≤ (Fintype.card (Word A):ℝ)*(2*Δ) := by
    unfold mass
    rw [Finset.sum_comm]
    refine (sum_le_sum (fun x _ => loads_at_word hW hn hj hd x)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  refine (sum_le_sum fun e _ => excess_cap (hW e) (weights_positive hW l r _)
    (incident_lower hW e hj) ht).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,mass_sum hn]
  have hh := div_le_div_of_nonneg_right hb ht.le
  rw [← mul_assoc,mul_div_cancel_right₀ _ ht.ne'] at hh
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Word A))]

theorem uniform_budget (hW : ∀ e x, 0 < W e x) (hn : ∀ x, ∑ e, W e x = 1) :
    (∑ e, excess (W e) (fun _ => 1)) ≤
      (Fintype.card E : ℝ) * Fintype.card (Word A) := by
  have hh (e : E) (x : Word A) : W e x ≤ 1 := by
    rw [← hn x]
    exact single_le_sum (f:=fun i => W i x) (fun i _ => (hW i x).le) (mem_univ _)
  have he (e : E) : excess (W e) (fun _ => 1) ≤ (Fintype.card (Word A) : ℝ) := by
    refine (excess_cap (hW e) (p:=fun _ => 1) (fun _ => one_pos) (hh e) one_pos).trans ?_
    have h : mass (fun _ : Word A => 1) = (Fintype.card (Word A) : ℝ) := by simp [mass]
    rw [Real.log_one,mul_zero,h,div_one,zero_add]
    exact sub_le_self _ (positive_mass (hW e)).le
  refine (sum_le_sum fun e _ => he e).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end BoundaryDomains.Bounds.Local
