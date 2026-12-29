import Theoretical.Bounds.LengthForms.FourLengths
import Theoretical.Bounds.LengthForms.TwoPairs
import Theoretical.Bounds.LengthForms.RealLength

/-! # The field-dependent dimension of the last complement -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem select_length (meyer : MeyerDiagonal) (hp : IsProjection P) (he : Entries F P)
    (hr : extra F < P.rank) (hx : 0 < x) (hf : F.admits x) :
    ∃ U, Column F P U x := by
  cases F with
  | rational =>
    obtain ⟨a,ha,rfl⟩ := rat_length (.inl rfl) hf hx
    exact four_lengths meyer hp he hr ha
  | gaussian =>
    obtain ⟨a,ha,rfl⟩ := rat_length (.inr rfl) hf hx
    exact two_pairs meyer hp he hr ha
  | real => exact real_length (.inl rfl) hp he hr hx
  | complex => exact real_length (.inr rfl) hp he hr hx

end BoundaryDomains.Bounds.Bag
