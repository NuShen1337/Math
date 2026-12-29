import Theoretical.Inverse.Matchings.MatchSites
import Theoretical.Inverse.Orders.Scalar

/-! # Rational realizations of scalar defects in all multiples of eight -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

theorem sites_repeat {s : ℚ} (hl : 0 ≤ s) (hr : s ≤ 1) (n : ℕ) :
    ∃ M : SiteMatrix n, Mᵀ * M = 1 ∧
      (1/4:ℚ) • ((2:ℚ) • (1 : SiteMatrix n) - M - Mᵀ) = s • (1 : SiteMatrix n) := by
  obtain ⟨U,hU,_,he⟩ := rational_scalar_block hl hr
  let A := fun _ : Fin n => U
  refine ⟨blockDiagonal A,?_,?_⟩
  · rw [blockDiagonal_transpose,← blockDiagonal_mul]
    simp only [A,hU]
    exact blockDiagonal_one
  · let M : Fin n → Matrix PairSite PairSite ℚ := fun _ => Uᵀ
    have hc : (1/4:ℚ) • ((2:ℚ) • (1 : Fin n → Matrix PairSite PairSite ℚ) - A - M) =
        s • (1 : Fin n → Matrix PairSite PairSite ℚ) := by
      funext i
      exact he
    have h := congrArg blockDiagonal hc
    rw [blockDiagonal_smul,blockDiagonal_sub,blockDiagonal_sub,blockDiagonal_smul,
      blockDiagonal_one,blockDiagonal_smul,blockDiagonal_one] at h
    rw [blockDiagonal_transpose]
    exact h

theorem rational_defect (F : Coeff) {s : ℚ} (hl : 0 ≤ s) (hr : s ≤ 1) (n : ℕ) :
    ∃ M : Square (8*n), M ∈ unitary (Square (8*n)) ∧ (∀ i j, F.admits (M i j)) ∧
      defect M = (s:ℂ) • (1 : Square (8*n)) := by
  obtain ⟨M,hu,he⟩ := sites_repeat hl hr n
  refine ⟨sitesMap n M,sites_unitary hu,sites_coeff _ _,?_⟩
  have hh := congrArg (sitesMap n) he
  rw [sites_scalar,map_sub,map_sub,sites_scalar,map_one,sites_scalar,sites_adjoint] at hh
  simpa [defect] using hh

end BoundaryDomains.Program
