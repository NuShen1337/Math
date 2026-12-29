import Theoretical.Bounds.LengthForms.PositiveRational
import Theoretical.Bounds.LengthForms.FiveVariables
import Theoretical.Bounds.LengthForms.MixNorm

/-! # Two Gaussian lines provide four rational coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem gaussian_norm (u v : ℚ) :
    star ((u:ℂ)+v*Complex.I) * ((u:ℂ)+v*Complex.I) = u^2+(v:ℂ)^2 := by
  simp only [star_add,star_mul',Complex.star_def,Complex.conj_I,map_ratCast]
  linear_combination -((v:ℂ)^2) * Complex.I_sq

theorem two_pairs (meyer : MeyerDiagonal) (h : IsProjection P)
    (hf : Entries .gaussian P) (hr : 2 ≤ P.rank) (ha : 0 < a) :
    ∃ U, Column .gaussian P U a := by
  obtain ⟨U,b,hb,hu,Q,hq⟩ := rational_step (.inr rfl) h hf (by omega)
  have h₁ := hq.rank
  obtain ⟨V,c,hc,hv,_⟩ := rational_step (.inr rfl) hq.proj hq.field (by omega)
  obtain ⟨u,v,w,t,ht⟩ := represent_four meyer hb hb hc hc ha
  have hf₀ (x y : ℚ) : Coeff.gaussian.admits ((x:ℂ)+y*Complex.I) := ⟨x,y,rfl⟩
  have he := add_scaled hu hq (scale_line hv (hf₀ w t)) (hf₀ u v)
  rw [gaussian_norm,gaussian_norm] at he
  have hg : ((u:ℂ)^2+(v:ℂ)^2)*b+((w:ℂ)^2+(t:ℂ)^2)*c = a := by
    rw [← ht]
    push_cast
    ring
  rw [hg] at he
  exact ⟨_,he⟩

end BoundaryDomains.Bounds.Bag
