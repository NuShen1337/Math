import Theoretical.Foundations.Correction.ReaderSlots
import Theoretical.Foundations.Correction.CorrectionScore

/-! # The deficit on the readers absorbs the error in the first axis -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

theorem correction_arithmetic {b l r u v c D w : ℝ}
    (hb : 102848 ≤ b) (hl : 1 ≤ l) (hc : 0 ≤ c) (hm : u ≤ D)
    (hr : u ≤ l*(r + 25712*c)) (hv : v + c = w*D) :
    b * (u+v) - 4*r ≤ (b*(1+w) - 4/l)*D := by
  have hl' : 0 < l := by linarith
  have ht : 4/l ≤ b := by
    apply le_trans _ (by linarith : (4:ℝ) ≤ b)
    exact (div_le_iff₀ hl').mpr (by linarith)
  have h₁ : (4/l)*u ≤ 4*r + 102848*c := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hl']
    linarith
  have h₂ := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht)
  have h₃ := mul_le_mul_of_nonneg_right hb hc
  have h₄ := congrArg (b * ·) hv
  linarith

theorem score_bound {P : Table (Site k) d} (hp : Fits F tests z P)
    (hd : 0 < d) (hz : 0 ≤ z) (ht : 25670*z < 1)
    (hw : ((k:ℝ)+1)*z < 1) (hn : 102848 ≤ n)
    (hb : ∀ j, ((P (.inl j)).rank:ℝ) ≤ (P (.inl 0)).rank + 25712 * lost P) :
    score (P ∘ (label (n := n))) ≤ (cap k n:ℝ) - 4 / ((k:ℝ)+1) := by
  have hm := general_cap hz (by simpa using hw : Fintype.card (Fin (k+1)) * z < 1) (main_fits hp)
  have hs := sum_le_sum (s := univ) fun i _ => hb i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
  have hs' : (totalRank (P ∘ Sum.inl):ℝ) ≤
      ((k:ℝ)+1)*((P (.inl 0)).rank + 25712 * lost P) := by
    simpa only [totalRank,Function.comp_apply,Nat.cast_sum] using hs
  have hv := congrArg Nat.cast (α := ℕ) (β := ℝ) (loss_account hp hz ht)
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) (occurrence_count P (by omega : 4 ≤ n))
  push_cast at hv he
  rw [← mul_assoc] at hv
  have ha := correction_arithmetic (by exact_mod_cast hn : (102848:ℝ) ≤ n)
    (by simp : (1:ℝ) ≤ (k:ℝ)+1) (by positivity) (Nat.cast_le.mpr hm) hs' hv
  unfold score cap
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith

end BoundaryDomains.Correction
