import Statement.Inverse.Switches.SwitchData
import Theoretical.Inverse.Shared.SharedEval
import Theoretical.Foundations.Quartic.FixedGaussian
import Mathlib.Tactic.Module

/-! # The arithmetic switch is invertible over rational inputs and singular at a circular root -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open RankCost
open scoped ComplexConjugate

theorem det_of_full {A : Square d} (ha : A.rank = d) : IsUnit A.det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  change Function.Injective A.mulVecLin
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  have hh := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at hh
  unfold Matrix.rank at ha
  omega

theorem eval_quartic (X : Table V d) (f : Expr V) :
    eval X (quarticTest f) = quartic (eval X f) := by
  simp [quarticTest,eval,eval_difference,eval_power,quartic]

theorem complex_quartic_zero (d : ℕ) :
    ∃ A : Square d, A ∈ unitary (Square d) ∧ quartic A = 0 := by
  obtain ⟨_,z,_,_,_,hz,_,hc,hn,_⟩ := four_points
  have h₀ : z ≠ 0 := by intro hh; simp [hh] at hn
  let A : Square d := z • (1 : Square d)
  have hu : Aᴴ * A = 1 := by
    simp only [A,conjTranspose_smul,Complex.star_def,hc,conjTranspose_one,Matrix.smul_mul,
      Matrix.one_mul,smul_smul,inv_mul_cancel₀ h₀,one_smul]
  have hq : quadratic smallTrace A = 0 := by
    rw [quadratic,← hz,sq]
    simp only [A,Matrix.smul_mul,Matrix.one_mul,add_mul,add_smul,smul_smul,inv_mul_cancel₀ h₀,one_smul]
    abel
  exact ⟨A,⟨hu,mul_eq_one_comm.mp hu⟩,by rw [factor_quartic,hq,Matrix.zero_mul]⟩

end BoundaryDomains.Program
