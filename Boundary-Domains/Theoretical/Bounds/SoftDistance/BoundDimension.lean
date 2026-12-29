import Statement.Bounds.LocalMaps.MapProblem

/-! # Fixing integer dimensions for both regimes -/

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

theorem close_budget (hΦ : 1 ≤ Φ) (he : 0 < ε) (Δ : ℕ) :
    (closeHeight Δ Φ ε : ℝ) ≤ 13*((Δ:ℝ)+1)*(1+(Φ^2-1)/ε) := by
  have hp : 0 ≤ (Φ^2-1)/ε := div_nonneg (by nlinarith) he.le
  unfold closeHeight
  rw [mul_div_assoc]
  refine le_trans (Nat.ceil_lt_add_one (by positivity)).le ?_
  nlinarith only [hp,Nat.cast_nonneg (α:=ℝ) Δ,mul_nonneg (Nat.cast_nonneg Δ) hp]

theorem sample_budget (hΦ : 1 ≤ Φ) (he : 0 < ε) (he' : ε ≤ 1) (hΔ : 0 < Δ) :
    (sampleHeight Δ Φ ε : ℝ) ≤ 144002*Φ^2*log (2*(Δ:ℝ))/ε^2 := by
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hl
  have hh : 1/2 ≤ log (2*(Δ:ℝ)) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (le_mul_of_one_le_right (by norm_num) (show (1:ℝ) ≤ Δ by exact_mod_cast hΔ)))
    linarith only [hl]
  have hh' : 0 < log (2*(Δ:ℝ)) := by linarith
  unfold sampleHeight
  refine le_trans (Nat.ceil_lt_add_one (by positivity)).le ?_
  have h := mul_le_mul (show 1 ≤ Φ^2 by nlinarith) hh (by norm_num) (sq_nonneg _)
  field_simp
  nlinarith

end BoundaryDomains.Bounds.Local
