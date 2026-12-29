import Theoretical.Bounds.SoftDistance.EdgeLengths

/-! # Two endpoint estimates imply a common distortion bound -/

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

theorem direction_error (M N : Block ℝ m d) {x : Block ℝ d 1} {a : ℝ} (ha : 0 ≤ a)
    (hx : 1 ≤ len x) (h : loss M N ((len x)⁻¹ • x) ≤ a^2) :
    |len (M*x)-len x| ≤ len x*a ∧ len (M-N) ≤ a := by
  have hp : 0 < len x := by linarith
  set q := (len x)⁻¹ • x
  unfold loss at h
  have hq : (len (M*q)-1)^2 ≤ a^2 := by
    linarith [energy_nonneg (M-N),sq_nonneg (len (N*q)-1)]
  have he : len x • (M*q) = M*x := by
    unfold q
    rw [← Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  constructor
  · rw [← he,len_scale,abs_of_pos hp,← mul_sub_one,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq.mp hq).trans_eq (abs_of_nonneg ha)) hp.le
  rw [← len_sq] at h
  nlinarith only [h,ha,sq_nonneg (len (M*q)-1),sq_nonneg (len (N*q)-1)]

theorem motion_error (M N : Block ℝ m d) {x y : Block ℝ d 1} {a : ℝ} (ha : 0 ≤ a)
    (hx : 1 ≤ len (x-y)) (hu : len (x-y) ≤ Φ) (hy : len y ≤ Φ)
    (h : loss M N ((len (x-y))⁻¹ • (x-y)) ≤ a^2) :
    |len (M*x-N*y)-len (x-y)| ≤ 2*Φ*a := by
  obtain ⟨h1,h2⟩ := direction_error M N ha hx h
  have he : (M*x-N*y)-M*(x-y) = (M-N)*y := by
    rw [Matrix.mul_sub,Matrix.sub_mul]
    abel
  have hc := len_sub (M*x-N*y) (M*(x-y))
  rw [he] at hc
  have hl := hc.trans ((len_mul _ _).trans
    (mul_le_mul h2 hy (len_nonneg _) ha))
  have hr := h1.trans (mul_le_mul_of_nonneg_right hu ha)
  refine (abs_sub_le _ (len (M*(x-y))) _).trans ?_
  linarith only [hl,hr]

theorem final_dilation {x y : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hx : 1 ≤ x)
    (hy : |y-x| ≤ ε/3) :
    x ≤ (1-ε/3)⁻¹*y ∧ (1-ε/3)⁻¹*y ≤ (1+ε)*x := by
  have h : (0:ℝ) < 1-ε/3 := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  rw [le_inv_mul_iff₀ h,inv_mul_le_iff₀ h]
  constructor
  · nlinarith
  have hg : 1+ε/3 ≤ (1-ε/3)*(1+ε) := by nlinarith
  linarith only [hu,mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ x),
    mul_le_mul_of_nonneg_left hx he.le]

end BoundaryDomains.Bounds.Local
