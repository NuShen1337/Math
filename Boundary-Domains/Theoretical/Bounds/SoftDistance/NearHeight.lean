import Theoretical.Bounds.SoftDistance.BoundDimension

/-! # The radial slack and the local sampling scale -/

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

theorem near_height (hΦ : 1 ≤ Φ) (he : 0 < ε) (Δ : ℕ) :
    ∃ η : ℝ, 0 < η ∧ 3*η*(Φ^2-1) ≤ ε/3 ∧
      (((1*(1+1*Δ):ℕ):ℝ)*(1+1/η)) ≤ closeHeight Δ Φ ε := by
  have hg : 0 ≤ Φ^2-1 := by nlinarith
  have hp : 0 < ε+12*(Φ^2-1) := by positivity
  refine ⟨ε/(ε+12*(Φ^2-1)),by positivity,?_,?_⟩
  · field_simp
    nlinarith [mul_nonneg he.le hg]
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  rw [div_div_eq_mul_div]
  exact le_of_eq (by field_simp; ring)

theorem sampled_height (hΦ : 1 ≤ Φ) (he : 0 < ε) (hΔ : 0 < Δ) :
    0 < sampleHeight Δ Φ ε ∧
      ∃ a : ℝ, 0 ≤ a ∧ 2*Φ*a ≤ ε/3 ∧
        4000*log (2*(Δ:ℝ))/(sampleHeight Δ Φ ε : ℝ) ≤ a^2 := by
  have hl := Real.log_pos (show 1 < 2*(Δ:ℝ) by
    linarith [show (1:ℝ) ≤ Δ by exact_mod_cast hΔ])
  have hp : 0 < Φ := by linarith
  have hm : 0 < sampleHeight Δ Φ ε := by unfold sampleHeight; positivity
  refine ⟨hm,ε/(6*Φ),by positivity,?_,?_⟩
  · exact le_of_eq (by field_simp; ring)
  have h := Nat.le_ceil (144000*Φ^2*Real.log (2*(Δ:ℝ))/ε^2)
  change _ ≤ (sampleHeight Δ Φ ε:ℝ) at h
  have hm' : (0:ℝ) < sampleHeight Δ Φ ε := by positivity
  rw [div_le_iff₀ (by positivity)] at h
  field_simp
  linarith only [h]

end BoundaryDomains.Bounds.Local
