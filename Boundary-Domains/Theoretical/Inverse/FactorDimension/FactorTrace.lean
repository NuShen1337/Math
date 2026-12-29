import Theoretical.Inverse.FactorDimension.UnitSupport

/-! # Traces of idempotents, including nonorthogonal products -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable [Algebra ℂ R] {τ : R → ℂ}

theorem tr_pos (h : Tracial.FiniteFactor τ) (hp : IsStarProjection P) : 0 ≤ (τ P).re := by
  have he := h.nonneg P
  rwa [Tracial.squareTwo,sa hp,sq hp] at he

theorem idem_trace (h : Tracial.FiniteFactor τ) (hc : RankRing.SupportCuts τ)
    (he : X*X=X) : 0 ≤ (τ X).re := by
  obtain ⟨P,hp,hf,hk,_⟩ := single_cuts hc X
  have ht := hk (1-X) (cut_zero he)
  rw [mul_sub,mul_one,sub_eq_zero] at ht
  rw [← hf,h.cyclic,← ht]
  exact tr_pos h hp

theorem proj_le (h : Tracial.FiniteFactor τ) (hc : RankRing.SupportCuts τ)
    (hp : IsStarProjection P) (he : X*X=X) (hl : P*X=X) (hr : X*P=X) :
    (τ X).re ≤ (τ P).re := by
  have hh := idem_trace h hc (X:=P-X) (by
    rw [sub_mul,mul_sub,mul_sub,sq hp,hl,hr,he,sub_self,sub_zero])
  have ht := h.additive (P-X) X
  rw [sub_add_cancel] at ht
  rw [ht,Complex.add_re]
  linarith

end BoundaryDomains.Free
