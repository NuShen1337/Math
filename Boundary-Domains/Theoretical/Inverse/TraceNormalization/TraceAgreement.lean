import Theoretical.Inverse.TraceNormalization.SpectralRounding

/-! # Positive additive functionals agreeing on projections have the same trace -/

noncomputable section
namespace BoundaryDomains.RankRing

open Tracial Filter Topology
open scoped Classical ComplexOrder ComplexStarModule CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
variable {τ : R → ℂ} {A B P Q : R}

variable {σ : R →+ ℂ}

theorem all_re_agree (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (hpos : ∀ a, 0 ≤ (σ (star a*a)).re)
    (hp : ∀ p, IsStarProjection p → (σ p).re = (τ p).re)
    (hs : ∀ a, σ (star a) = star (σ a)) (x : R) : (σ x).re = (τ x).re := by
  have h := positive_re_agrees F hn hpos hp (star_mul_self_nonneg (x+1))
  have hx := positive_re_agrees F hn hpos hp (star_mul_self_nonneg x)
  have ho := hp 1 (IsStarProjection.one R)
  rw [star_add,star_one,add_mul,one_mul,mul_add,mul_one] at h
  simp only [map_add,F.additive,Complex.add_re,hs,F.adjoint,Complex.star_def,
    Complex.conj_re] at h
  linarith

theorem additive_trace_agrees (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (hpos : ∀ a, 0 ≤ (σ (star a*a)).re)
    (hp : ∀ p, IsStarProjection p → (σ p).re = (τ p).re)
    (hs : ∀ a, σ (star a) = star (σ a))
    (hi : ∀ a, σ (Complex.I • a) = Complex.I * σ a) (x : R) : σ x = τ x := by
  apply Complex.ext
  · exact all_re_agree F hn hpos hp hs x
  have h := all_re_agree F hn hpos hp hs (Complex.I • x)
  simpa only [hi,F.linear,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
    neg_inj] using h

end BoundaryDomains.RankRing
