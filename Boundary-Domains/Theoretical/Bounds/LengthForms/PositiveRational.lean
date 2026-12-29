import Theoretical.Bounds.LengthForms.NormColumn
import Theoretical.Bounds.LengthForms.LineSplit

/-! # Rational lengths on a rational or Gaussian rational subspace -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem of_re (hx : 0 < x) : (x.re:ℂ) = x := by
  exact Complex.ext rfl (Complex.pos_iff.mp hx).2

theorem rat_length (h : F = .rational ∨ F = .gaussian) (hx : F.admits x) (hp : 0 < x) :
    ∃ a : ℚ, 0 < a ∧ (a:ℂ) = x := by
  have he := of_re hp
  have hr := (Complex.pos_iff.mp hp).1
  rcases h with rfl|rfl
  · obtain ⟨a,ha⟩ := hx
    refine ⟨a,?_,ha.symm⟩
    rw [ha,Complex.ratCast_re] at hr
    exact_mod_cast hr
  obtain ⟨a,b,ha⟩ := hx
  have hh : x.re = a := by rw [ha]; simp
  rw [hh] at he hr
  exact ⟨a,by exact_mod_cast hr,by simpa using he⟩

theorem rational_step (h : F = .rational ∨ F = .gaussian)
    (hp : IsProjection P) (hf : Entries F P) (hr : 0 < P.rank) :
    ∃ (U : Block ℂ d 1) (a : ℚ), 0 < a ∧ Column F P U a ∧
      ∃ Q, Remaining F P Q U := by
  obtain ⟨x,hx,he,U,hu⟩ := sample_line hp hf hr
  obtain ⟨a,ha,rfl⟩ := rat_length h he hx
  exact ⟨U,a,ha,hu,remove_line hp hf hu hx⟩

end BoundaryDomains.Bounds.Bag
