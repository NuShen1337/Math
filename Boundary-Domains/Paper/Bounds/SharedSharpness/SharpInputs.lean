import Paper.Bounds.SharedSharpness.SupportIndex
import Paper.Bounds.SharedSharpness.AxisLength

/-! # Sharpness for repeated and independent single-coordinate constraints -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

theorem shared_extremes (p : ℕ) [Fact p.Prime] (hd : 0 < d) :
    let i : Fin d := ⟨0,hd⟩
    (∀ j : Fin d, length (coordinatePole p j) p = 1) ∧
    Nat.log p (⨅ _ : Fin d, inputs (coordinatePole p i) p).index = 1 ∧
    Nat.log p (⨅ j : Fin d, inputs (coordinatePole p j) p).index = d := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  refine ⟨coordinate_length p,?_,?_⟩
  · rw [repeated_length,Finset.sup_const univ_nonempty,coordinate_length]
  rw [independent_length p (coordinate_support p)]
  simp [coordinate_length]

end BoundaryDomains.Bounds.LocalIndex
