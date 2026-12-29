import Statement.Bounds.FiniteGram.DiagonalCertificate
import Theoretical.Bounds.SpectralBounds.GramMass

/-! # Diagonalization gives the count with multiplicity -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}

theorem count_roots (s : Fin n → ℝ) (t : ℝ) :
    ((univ.val.map (fun i => (s i:ℂ))).filter (fun z => t < z.re)).card =
      (univ.filter fun i => t < s i).card := by
  rw [Multiset.filter_map,Multiset.card_map]
  simp only [Function.comp_def,Complex.ofReal_re]
  rfl

theorem count_above (hh : H.PosSemidef) {U : Square n} {s : Fin n → ℝ}
    (hu : Uᴴ*U = 1) (he : H = U * diagonal (fun i => (s i : ℂ)) * Uᴴ) (t : ℝ) :
    above hh t = (univ.filter fun i => t < s i).card := by
  have hr : H.charpoly.roots = univ.val.map (fun i => (s i:ℂ)) := by
    rw [he,charpoly_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul,charpoly_diagonal,
      Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [above,← count_roots,← count_roots,← hr,hh.isHermitian.roots_charpoly_eq_eigenvalues]
  rfl

end BoundaryDomains.Bounds.Spectral
