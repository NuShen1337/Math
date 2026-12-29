import Statement.Inverse.Shared.MatchData
import Theoretical.Foundations.Coefficients.FieldArithmetic
import Mathlib.Tactic.Module

/-! # Changing coordinates and embedding rational matrices into complex matrices -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

theorem sites_entry (M : SiteMatrix n) (i j : Fin (8*n)) :
    sitesMap n M i j = (M ((sitesEquiv n).symm i) ((sitesEquiv n).symm j) : ℂ) := by
  change (algebraMap ℚ ℂ) _ = _
  simp

theorem sites_coeff (F : Coeff) (M : SiteMatrix n) (i j : Fin (8*n)) :
    F.admits (sitesMap n M i j) := by
  rw [sites_entry]
  exact F.rational_scalar _

theorem sites_adjoint (M : SiteMatrix n) : sitesMap n Mᵀ = (sitesMap n M)ᴴ := by
  ext i j
  simp [conjTranspose_apply,sites_entry]

theorem sites_scalar (q : ℚ) (M : SiteMatrix n) :
    sitesMap n (q • M) = (q:ℂ) • sitesMap n M := by
  ext i j
  simp [sites_entry]

theorem sites_unitary {M : SiteMatrix n} (hm : Mᵀ * M = 1) :
    sitesMap n M ∈ unitary (Square (8*n)) := by
  have hh : (sitesMap n M)ᴴ * sitesMap n M = 1 := by rw [← sites_adjoint,← map_mul,hm,map_one]
  exact ⟨hh,mul_eq_one_comm.mp hh⟩

theorem sites_projection {M : SiteMatrix n} (hm : Mᵀ = M) (hi : M*M = M) :
    IsProjection (sitesMap n M) := by
  exact ⟨by rw [← sites_adjoint,hm],by rw [← map_mul,hi]⟩

theorem reflected_defect (hp : IsProjection A) :
    (1-(2:ℂ) • A) ∈ unitary (Square d) ∧ defect (1-(2:ℂ) • A) = A := by
  have ha : (1-(2:ℂ) • A)ᴴ = 1-(2:ℂ) • A := by simp [hp.hermitian]
  have he : (1-(2:ℂ) • A)ᴴ * (1-(2:ℂ) • A) = 1 := by
    rw [ha,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,hp.idem]
    module
  refine ⟨⟨he,mul_eq_one_comm.mp he⟩,?_⟩
  rw [defect,ha]
  module

end BoundaryDomains.Program
