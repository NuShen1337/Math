import Theoretical.Foundations.PrintedCorrection.FrameLoss

/-! # The common deficit absorbs every change of the distinguished rank -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

variable {P : Table (Site k) d}

theorem first_deficit (P : Table (Site k) d) :
    (d:ℝ) ≤ frameRank P + (loss P:ℝ) := by
  have hs : d - frameRank P ≤ loss P := by unfold loss; exact Nat.le_add_right _ _
  exact_mod_cast (show d ≤ frameRank P + loss P by omega)

theorem corrected_zero (P : Table (Site k) d)
    (hb : ∀ j, ((P (.inl j)).rank:ℝ) ≤ (P (.inl 0)).rank + 1284 * loss P) :
    (d:ℝ) ≤ ((k:ℝ)+4)*((P (.inl 0)).rank + 1285 * loss P) := by
  have hs := sum_le_sum (s := univ) fun i _ => hb i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at hs
  have hs' : (frameRank P:ℝ) ≤ ((k:ℝ)+4)*((P (.inl 0)).rank + 1284 * loss P) := by
    simpa only [frameRank,totalRank,Function.comp_apply,Nat.cast_sum] using hs
  have hl := first_deficit P
  nlinarith [(Nat.cast_nonneg (α := ℝ) k),(Nat.cast_nonneg (α := ℝ) (loss P))]

theorem budget_arithmetic {l r c q w D v : ℝ}
    (hl : 0 < l) (hc : 0 ≤ c) (hw : 21797 ≤ w)
    (hr : D ≤ l * (r + 1285*c)) (hv : v+c = q*D) :
    w*v - 4*r + 5*c ≤ (w*q-4/l)*D := by
  have h₁ : 4/l*D ≤ 4*r + 5140*c := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    linarith
  have h₂ := mul_le_mul_of_nonneg_right hw hc
  have h₃ := congrArg (w * ·) hv
  linarith

theorem score_bound (h : Fits F tests z P) (hz : 0 ≤ z) (hw : ((k:ℝ)+4)*z < 1)
    (hd : 0 < d) (hn : 21797 ≤ n)
    (hb : ∀ j, ((P (.inl j)).rank:ℝ) ≤ (P (.inl 0)).rank + 1284 * loss P) :
    score (P ∘ (label (n := n))) + 5*(loss P:ℝ)/d ≤
      n * (1+5*((k:ℝ)+3)) - 4 / ((k:ℝ)+4) := by
  have ht := corrected_zero P hb
  have hv := congrArg (Nat.cast : ℕ → ℝ) (losses h hz hw)
  have he := congrArg (Nat.cast : ℕ → ℝ) (clone_count P (by omega : 4 ≤ n))
  push_cast at hv he
  have ha := budget_arithmetic (by positivity : 0 < (k:ℝ)+4)
    (Nat.cast_nonneg _) (by exact_mod_cast hn : (21797:ℝ) ≤ n) ht hv
  unfold score
  rw [← add_div,div_le_iff₀ (by positivity)]
  linarith

end BoundaryDomains.PrintedCorrection
