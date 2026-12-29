import Statement.Foundations.FiniteDecision.ElevenData
import Statement.Inverse.FiniteTrace.FactorDataII

/-! # Left multiplication on the trace pre-Hilbert space -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Tracial

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem trace_core (h : FiniteFactor τ) :
    ∃ c : InnerProductSpace.Core ℂ R, ∀ X Y, c.inner X Y = τ (star X * Y) := by
  refine ⟨{
    inner := fun X Y => τ (star X * Y)
    conj_inner_symm := ?_
    re_inner_nonneg := h.nonneg
    add_left := ?_
    smul_left := ?_
    definite := ?_ },fun _ _ => rfl⟩
  · intro X Y
    change star (τ (star Y * X)) = _
    rw [← h.adjoint,star_mul,star_star]
  · intro X Y Z
    rw [star_add,add_mul,h.additive]
  · intro X Y a
    change τ (star (a • X) * Y) = star a * τ (star X * Y)
    rw [Algebra.smul_def,star_mul,h.scalarStar,← Algebra.commutes, mul_assoc,
      ← Algebra.smul_def,h.linear]
  · intro X hx
    exact (h.faithful X).mp (congrArg Complex.re hx)

theorem trace_bounded (h : FiniteFactor τ) (X : R) :
    ∃ b : ℝ, ∀ Y : R, Real.sqrt (squareTwo τ (X*Y)) ≤ b * Real.sqrt (squareTwo τ Y) := by
  obtain ⟨C,hC⟩ := h.boundedLeft X
  refine ⟨√C,fun Y => (Real.sqrt_le_sqrt (hC Y)).trans_eq ?_⟩
  exact Real.sqrt_mul' C (h.nonneg Y)

omit [Algebra ℂ R] in
theorem trace_unitary {U : R} (hu : U ∈ unitary R) (Y : R) :
    squareTwo τ (U*Y) = squareTwo τ Y := by
  rw [squareTwo,squareTwo,star_mul,mul_assoc,← mul_assoc (star U),hu.1,one_mul]

theorem trace_nontrivial (h : FiniteFactor τ) : Nontrivial R := by
  refine ⟨1,0,fun e => one_ne_zero (α := ℂ) ?_⟩
  rw [← h.normalized 1,← h.normalized 0,map_zero,map_one,e]

end BoundaryDomains.FiniteTest
