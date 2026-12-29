import Theoretical.Inverse.Switchboard.OrderShuffle
import Theoretical.Inverse.Switchboard.ScalarsOnSites

/-! # A rational permutation conjugates every scalar site matrix -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem site_permutation (F : Coeff) (b : Bool) (n : ℕ) :
    ∃ M : Square (8*n), M ∈ unitary (Square (8*n)) ∧
      (∀ i j, F.admits (M i j)) ∧ ∀ v : Fin n → ℚ,
        M * display v * Mᴴ = display (v ∘ shuffle b) := by
  obtain ⟨σ,hσ⟩ := shuffle_permutation b n
  let e : Equiv.Perm (Sites n) := Equiv.prodCongr (Equiv.refl _) σ
  let P := (1 : SiteMatrix n).submatrix e (Equiv.refl _)
  have he : Pᵀ = (1 : SiteMatrix n).submatrix (Equiv.refl _) e := by
    simp only [P,transpose_submatrix,transpose_one]
  have hu : Pᵀ*P = 1 := by
    rw [he]
    simp only [P,submatrix_mul_equiv,Matrix.one_mul,submatrix_one_equiv]
  refine ⟨_,sites_unitary hu,sites_coeff _ _,fun v => ?_⟩
  rw [display,display,← sites_adjoint,← map_mul,← map_mul,he,show P =
    (1 : SiteMatrix n).submatrix e (Equiv.refl _) from rfl,one_submatrix_mul,
    mul_submatrix_one,scalar_diagonal,scalar_diagonal]
  congr 1
  ext i j
  by_cases ij : i = j
  · subst j
    simp [e,hσ]
  · have hn : Prod.map id (⇑σ) i ≠ Prod.map id (⇑σ) j := fun he => ij (e.injective he)
    simp [e,hn,ij]

end BoundaryDomains.Clock
