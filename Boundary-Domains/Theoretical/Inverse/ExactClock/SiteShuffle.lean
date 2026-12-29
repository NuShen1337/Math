import Statement.Inverse.Interpolation.ExactInputs
import Theoretical.Inverse.Switchboard.OrderShuffle
import Theoretical.Inverse.Spectra.OrderedPair

/-! # The two interleaving permutations on diagonal complex matrices -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem site_shuffle (b : Bool) (v : Fin d → ℝ) :
    ∃ M : Square d, M ∈ unitary (Square d) ∧
      M * lines v * Mᴴ = lines (v ∘ shuffle b) := by
  obtain ⟨e,he⟩ := shuffle_permutation b d
  obtain ⟨W,hw⟩ := Ordered.permute e (lines v)
  refine ⟨W.val,W.property,?_⟩
  rw [← star_eq_conjTranspose,← hw,lines,lines,submatrix_diagonal_equiv,diagonal_eq_diagonal_iff]
  intro i
  simp [he]

end BoundaryDomains.Clock.Curve
