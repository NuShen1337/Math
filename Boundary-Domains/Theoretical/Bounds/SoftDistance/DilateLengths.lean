import Theoretical.Bounds.SoftDistance.LengthChange

/-! # Changing all output coordinates at one common scale -/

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
variable {d s : ℕ} {Φ ε η : ℝ} {G : Worst.Test V s Δ}
  {X : V → Block ℝ d 1}

theorem finish_distances (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ)
    (he : 0 < ε) (he' : ε ≤ 1) (hsoft : ∀ u v, v ∈ G.adj u → G.fixed u v = false)
    (Y : V → Block ℝ m 1)
    (hy : ∀ u v, v ∈ G.adj u →
      |len (Y u-Y v)-len (X u-X v)| ≤ ε/3) :
    ∃ Z : V → Block ℝ m 1, Worst.MetricFits G X Z ε := by
  refine ⟨fun v => (1-ε/3)⁻¹ • Y v,fun u v huv => ?_⟩
  have hp : (0:ℝ) < 1-ε/3 := by linarith
  have hn : u ≠ v := by
    intro h
    subst v
    exact G.loopless u huv
  obtain ⟨hl,hh⟩ := final_dilation he he' (aspect_length hΦ hx _ _ hn).1 (hy _ _ huv)
  refine ⟨by simp [hsoft u v huv],?_⟩
  rw [← smul_sub,← len_sq,← len_sq,len_scale,abs_of_pos (inv_pos.mpr hp),← mul_pow]
  exact ⟨pow_le_pow_left₀ (len_nonneg _) hl 2,
    pow_le_pow_left₀ ((len_nonneg _).trans hl) hh 2⟩

theorem finish_squared (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ)
    (he : 0 < ε) (he' : ε ≤ 1) (hsoft : ∀ u v, v ∈ G.adj u → G.fixed u v = false)
    (Y : V → Block ℝ m 1)
    (hy : ∀ u v, v ∈ G.adj u →
      |energy (Y u-Y v)-energy (X u-X v)| ≤ ε/3) :
    ∃ Z : V → Block ℝ m 1, Worst.MetricFits G X Z ε := by
  refine finish_distances hΦ hx he he' hsoft Y ?_
  intro u v huv
  have hn : u ≠ v := by
    intro h
    subst v
    exact G.loopless u huv
  have h := hy u v huv
  rw [← len_sq,← len_sq,sq_sub_sq,mul_comm,abs_mul] at h
  refine le_trans (le_mul_of_one_le_right (abs_nonneg _) ?_) h
  refine le_trans ?_ (le_abs_self _)
  linarith only [(aspect_length hΦ hx u v hn).1,len_nonneg (Y u-Y v)]

end BoundaryDomains.Bounds.Local
