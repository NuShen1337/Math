import Theoretical.Inverse.Switchboard.OrderShuffle
import Theoretical.Inverse.Switchboard.ScalarsOnSites
import Theoretical.Inverse.RationalPath.PathBounds

/-! # Only the first site can carry a residual -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem display_diagonal (v : Fin n → ℚ) :
    display v = Matrix.diagonal (fun i : Fin (8*n) => (v ((sitesEquiv n).symm i).2 : ℂ)) := by
  ext i j
  rw [display,sites_entry,scalar_diagonal]
  by_cases ij : i = j
  · subst j
    simp
  · simp [ij]

theorem first_rank (v : Fin n → ℚ) (h : ∀ i, v i ≠ 0 → i.val = 0) :
    (display v).rank ≤ 8 := by
  rw [display_diagonal,rank_diagonal]
  let E := (sitesEquiv n).symm
  have hi : Function.Injective (fun i : {i : Fin (8*n) // (v (E i).2 : ℂ) ≠ 0} => (E i).1) := by
    intro i j hij
    have hx := h (E i).2 (fun he => i.property (by simp [he]))
    have hy := h (E j).2 (fun he => j.property (by simp [he]))
    exact Subtype.ext (E.injective (Prod.ext hij (Fin.ext (hx.trans hy.symm))))
  simpa [PairSite] using Fintype.card_le_of_injective _ hi

theorem display_norm (v : Fin n → ℚ) (ht : 0 ≤ t) (h : ∀ i, |(v i:ℝ)| ≤ t) :
    ‖display v‖ ≤ t := by
  rw [display_diagonal,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg ht]
  intro i
  rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
  exact h ((sitesEquiv n).symm i).2

end BoundaryDomains.Clock
