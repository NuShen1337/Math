import Theoretical.Foundations.FiniteDecision.ElementLaws

/-! # The exact range of the scalar coordinate -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem affine_scalar (a : ℂ) :
    affine a (star a) = (scalar a.re : ℂ) := by
  rw [affine,Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,
    Complex.star_def,Complex.add_conj,scalar]
  push_cast
  ring

theorem scalar_range {a : ℂ} (ha : ‖a‖ = 1) :
    1/2 ≤ scalar a.re ∧ scalar a.re ≤ 2 := by
  have ht := Complex.abs_re_le_norm a
  rw [ha,abs_le] at ht
  unfold scalar
  constructor <;> linarith

theorem phase_lift {x : ℝ} (h : 1/2 ≤ x ∧ x ≤ 2) :
    phase x ∈ unitary ℂ ∧ affine (phase x) (star (phase x)) = (x:ℂ) := by
  have hlo : -1 ≤ (4*x-5)/3 := by linarith
  have hhi : (4*x-5)/3 ≤ 1 := by linarith
  have hs : 0 ≤ 1 - ((4*x-5)/3)^2 := by nlinarith
  have ht : Complex.normSq (phase x) = 1 := by
    rw [Complex.normSq_apply,phase]
    simp only [← sq,Real.sq_sqrt hs]
    ring
  have hv : phase x * star (phase x) = 1 := by rw [Complex.star_def,Complex.mul_conj,ht];simp
  refine ⟨⟨(mul_comm _ _).trans hv,hv⟩,?_⟩
  rw [affine_scalar]
  apply congrArg Complex.ofReal
  dsimp only [scalar,phase]
  ring

theorem embed_unitary {a : ℂ} (h : a ∈ unitary ℂ) :
    algebraMap ℂ (Square d) a ∈ unitary (Square d) := by
  have hs : star (algebraMap ℂ (Square d) a) = algebraMap ℂ (Square d) (star a) := by
    simp only [Algebra.algebraMap_eq_smul_one,star_smul,star_one]
  exact ⟨by rw [hs,← map_mul,h.1,map_one],by rw [hs,← map_mul,h.2,map_one]⟩

theorem embed_signal {x : ℝ} (h : 1/2 ≤ x ∧ x ≤ 2) :
    affine (algebraMap ℂ (Square d) (phase x)) (star (algebraMap ℂ (Square d) (phase x))) =
      algebraMap ℝ (Square d) x := by
  have hs : star (algebraMap ℂ (Square d) (phase x)) =
      algebraMap ℂ (Square d) (star (phase x)) := by
    simp only [Algebra.algebraMap_eq_smul_one,star_smul,star_one]
  rw [hs]
  refine (map_affine (Algebra.ofId ℂ (Square d)) (phase x) (star (phase x))).symm.trans ?_
  rw [(phase_lift h).2]
  exact (IsScalarTower.algebraMap_apply ℝ ℂ _ x).symm

end BoundaryDomains.FiniteTest
