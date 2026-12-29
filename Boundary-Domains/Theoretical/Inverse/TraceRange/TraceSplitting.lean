import Theoretical.Inverse.FactorComparison.ProjectionRemainders

/-! # Successive splitting in the absence of minimal projections -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ} {P Q V W : R}

theorem small_from_splitting
    (ht : (τ 1).re = 1) (ha : ∀ X Y, τ (X+Y) = τ X + τ Y)
    (hpos : ∀ P, IsStarProjection P → P ≠ 0 → 0 < (τ P).re)
    (hs : ∀ P : R, IsStarProjection P → P ≠ 0 →
      ∃ Q, IsStarProjection Q ∧ Q*P = Q ∧ Q ≠ 0 ∧ Q ≠ P)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P, IsStarProjection P ∧ 0 < (τ P).re ∧ (τ P).re < ε := by
  have hz : τ 0 = 0 := by simpa using (ha 0 0).symm
  have h (n : ℕ) : ∃ P, IsStarProjection P ∧ 0 < (τ P).re ∧ (τ P).re ≤ (1/2:ℝ)^n := by
    induction n with
    | zero => exact ⟨1,.one R,by rw [ht]; norm_num,by rw [ht,pow_zero]⟩
    | succ n ih =>
      obtain ⟨P,hp,htp,hb⟩ := ih
      obtain ⟨Q,hq,he,hn,hne⟩ := hs P hp (by rintro rfl; simp [hz] at htp)
      rw [pow_succ]
      rcases le_total (τ Q).re ((1/2:ℝ)^n * (1/2)) with h|h
      · exact ⟨Q,hq,hpos Q hq hn,h⟩
      have hr := (residual_projection hp hq he).1
      refine ⟨P-Q,hr,hpos _ hr (sub_ne_zero.mpr hne.symm),?_⟩
      have hh := congrArg Complex.re (ha (P-Q) Q)
      rw [sub_add_cancel,Complex.add_re] at hh
      linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show (1/2 : ℝ) < 1 by norm_num)
  obtain ⟨P,hp,hu,hv⟩ := h n
  exact ⟨P,hp,hu,hv.trans_lt hn⟩

end BoundaryDomains.Tracial
