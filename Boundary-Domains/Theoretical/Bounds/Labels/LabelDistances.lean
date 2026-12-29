import Theoretical.Bounds.Labels.LabelSize
import Theoretical.Bounds.Anchors.SignAxis

/-! # Uniform interval estimates for nominal squared distances -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {ζ : ℝ}

theorem label_interval (hz : 0 < ζ) (ha : α^2 = (1+ζ)/2)
    (hb : b^2 = ζ/4) (hu : u = b^2/(1+ζ))
    {x y : Space B} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : |⟪x,y⟫_ℝ| < u)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 4*b^2) :
    1 ≤ ‖α • x - α • y‖^2 + e ∧ ‖α • x - α • y‖^2 + e ≤ 1+3*ζ := by
  have h₀ := (reserve_size hz hb hu).2.2.1
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have hp : 0 < 1+ζ := by positivity
  have hl := mul_lt_mul_of_pos_left h₁ hp
  have hr := mul_lt_mul_of_pos_left h₂ hp
  have hh : ‖α • x - α • y‖^2 = (1+ζ)*(1-⟪x,y⟫_ℝ) := by
    rw [← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,ha,norm_sub_sq_real,hx,hy]
    ring
  rw [hh]
  constructor <;> linarith

theorem term_interval {x y : Space n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (b : ℝ)
    (i j : Bool) : 0 ≤ 2*b^2*(1-sign i*sign j*⟪x,y⟫_ℝ) ∧
    2*b^2*(1-sign i*sign j*⟪x,y⟫_ℝ) ≤ 4*b^2 := by
  have h : |sign i*sign j*⟪x,y⟫_ℝ| ≤ 1 := by
    rw [abs_mul,abs_mul,sign_abs,sign_abs,one_mul,one_mul]
    simpa only [hx,hy,one_mul] using abs_real_inner_le_norm x y
  obtain ⟨hl,hr⟩ := abs_le.mp h
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hr),?_⟩
  exact (mul_le_mul_of_nonneg_left (show 1-sign i*sign j*⟪x,y⟫_ℝ ≤ 2 by linarith)
    (by positivity : 0 ≤ 2*b^2)).trans_eq (by ring)

end BoundaryDomains.Bounds.Anchor
