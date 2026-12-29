import Theoretical.Bounds.ReadMetric.Mixed
import Theoretical.Bounds.Reserve.CrossDistance

/-! # Averaging the one-sided error on squared distances -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

theorem mean_const (hp : 0 < p) (t : ℝ) :
    (∑ _ : Fin p, ∑ _ : Fin p, t) / (p:ℝ)^2 = t := by
  simp
  field_simp

theorem mean_bound (hp : 0 < p) {t e : ℝ} {X Y : Label p → Space m}
    (i j : Bool) (he : 0 ≤ e) (he' : e ≤ 1) (ht : t ≤ 2)
    (hf : ∀ a b, t ≤ ‖X (i,a) - Y (j,b)‖^2 ∧ ‖X (i,a) - Y (j,b)‖^2 ≤ (1+e)^2 * t) :
    t ≤ meanDist X Y i j ∧ meanDist X Y i j ≤ t + 6*e := by
  have hu : (1+e)^2 * t ≤ t + 6*e := by
    nlinarith [mul_nonneg (show 0 ≤ (1+e)^2-1 by nlinarith) (sub_nonneg.mpr ht)]
  unfold meanDist
  constructor
  · apply (mean_const hp t).symm.trans_le
    exact div_le_div_of_nonneg_right (sum_le_sum fun a _ =>
      sum_le_sum fun b _ => (hf a b).1) (sq_nonneg _)
  · apply le_trans _ (mean_const hp _).le
    exact div_le_div_of_nonneg_right (sum_le_sum fun a _ =>
      sum_le_sum fun b _ => (hf a b).2.trans hu) (sq_nonneg _)

theorem mean_decode {t e : ℝ} (hh : 0 < h) (X Y : Label p → Space m)
    (hb : ∀ i j, between h t i j ≤ meanDist X Y i j ∧
      meanDist X Y i j ≤ between h t i j + 6*e) :
    |⟪decoded h X,decoded h Y⟫_ℝ - t| ≤ 12 * e / h := by
  have h₁ := hb false false
  have h₂ := hb false true
  have h₃ := hb true false
  have h₄ := hb true true
  norm_num [between,sign] at h₁ h₂ h₃ h₄
  rw [le_div_iff₀ hh]
  have h' (x : ℝ) : |x| * h = |x*h| := by rw [abs_mul,abs_of_pos hh]
  rw [h',abs_le]
  constructor <;> linarith [signed_mean hh X Y]

end BoundaryDomains.Bounds.Bridge
