import Theoretical.Foundations.FiniteDecision.TraceSpace
import Theoretical.Foundations.FiniteDecision.ContractiveCharacter

/-! # Characters contract unitaries in a finite factor -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Tracial

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem trace_character (h : FiniteFactor τ) (S : Subalgebra ℂ R) [IsMulCommutative S] :
    ∃ χ : S →ₐ[ℂ] ℂ, ∀ x : S, (x : R) ∈ unitary R → ‖χ x‖ ≤ 1 := by
  have := trace_nontrivial h
  obtain ⟨c,hc⟩ := trace_core h
  let _ : InnerProductSpace.Core ℂ R := c
  let _ : NormedAddCommGroup R := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : NormedSpace ℂ R := InnerProductSpace.Core.toNormedSpace
  have hn (x : R) : ‖x‖ = Real.sqrt (squareTwo τ x) := by
    change Real.sqrt (c.inner x x).re = _
    rw [hc]
    rfl
  choose K hK using trace_bounded h
  let L (x : R) : R →L[ℂ] R := (LinearMap.mul ℂ R x).mkContinuous (K x) fun y => by
    rw [hn,hn];exact hK x y
  let φ : R →ₐ[ℂ] (R →L[ℂ] R) :=
    { toFun := L
      map_one' := by ext y; exact one_mul y
      map_zero' := by ext y; exact zero_mul y
      map_add' := by intro x y;ext z;exact add_mul _ _ _
      map_mul' := by intro x y;ext z;exact mul_assoc _ _ _
      commutes' := by intro r;ext z;exact (Algebra.smul_def r z).symm }
  obtain ⟨χ,hχ⟩ := character_bound (φ.comp S.val)
  refine ⟨χ,fun x hx => (hχ x).trans ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  change ‖(x:R)*y‖ ≤ 1*‖y‖
  rw [hn,hn,trace_unitary hx,one_mul]

end BoundaryDomains.FiniteTest
