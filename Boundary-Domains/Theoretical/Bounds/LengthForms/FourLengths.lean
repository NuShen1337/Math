import Theoretical.Bounds.LengthForms.PositiveRational
import Theoretical.Bounds.LengthForms.FiveVariables
import Theoretical.Bounds.LengthForms.MixNorm

/-! # Four orthogonal rational lines suffice -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem four_lengths (meyer : MeyerDiagonal) (h : IsProjection P)
    (hf : Entries .rational P) (hr : 4 ≤ P.rank) (ha : 0 < a) :
    ∃ U, Column .rational P U a := by
  obtain ⟨U,b,hb,hu,Q,hq⟩ := rational_step (.inl rfl) h hf (by omega)
  have h₁ := hq.rank
  obtain ⟨V,c,hc,hv,R,hr'⟩ := rational_step (.inl rfl) hq.proj hq.field (by omega)
  have h₂ := hr'.rank
  obtain ⟨W,e,he,hw,S,hs⟩ := rational_step (.inl rfl) hr'.proj hr'.field (by omega)
  have h₃ := hs.rank
  obtain ⟨Y,f,hf',hy,_⟩ := rational_step (.inl rfl) hs.proj hs.field (by omega)
  obtain ⟨u,v,w,t,ht⟩ := represent_four meyer hb hc he hf' ha
  have ht' := scale_line hy (Coeff.rational_scalar _ t)
  have hw' := add_scaled hw hs ht' (Coeff.rational_scalar _ w)
  have hv' := add_scaled hv hr' hw' (Coeff.rational_scalar _ v)
  have hu' := add_scaled hu hq hv' (Coeff.rational_scalar _ u)
  rw [← ht]
  push_cast
  refine ⟨(u:ℂ) • U + ((v:ℂ) • V + ((w:ℂ) • W+(t:ℂ) • Y)),?_⟩
  convert hu' using 1
  simp
  ring

end BoundaryDomains.Bounds.Bag
