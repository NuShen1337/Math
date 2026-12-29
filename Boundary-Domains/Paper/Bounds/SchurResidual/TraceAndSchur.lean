import Paper.Bounds.SchurResidual.SchurComplexity
import Theoretical.Foundations.FiniteTestCost.VertexOutput

/-! # The integer trace verifier and Schur elimination reject precisely the same edges -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix FiniteTest
open scoped Matrix Matrix.Norms.L2Operator

variable {d b q : ℕ} {U V : IntBlock d}

theorem same_edge_test (b p q : ℕ) (U V : IntBlock d) :
    (FiniteVerify.edge b p q U V).result = edgeCheck b p q U V := by
  apply Bool.eq_iff_iff.mpr
  exact (FiniteVerify.value_edge _ _ _ _ _).trans (residual_correct _ _).symm

theorem rejection_certificate (p : ℕ) (hb : 0 < b) (hq : 0 < q)
    (hu : ∀ i j, |(U i j).re| ≤ (b:ℤ) ∧ |(U i j).im| ≤ (b:ℤ))
    (hv : ∀ i j, |(V i j).re| ≤ (b:ℤ) ∧ |(V i j).im| ≤ (b:ℤ)) :
    (FiniteVerify.edge b p q U V).result = false ↔
      ∃ x : Fin d → ℂ, (∀ i, Coeff.gaussian.admits (x i)) ∧
        quad (scalarMap (FiniteTest.residual ((q:GaussianInt) • (U*V)) (p*b*b))) x < 0 := by
  rw [same_edge_test]
  constructor
  · intro hf
    obtain ⟨x,hx,h⟩ := (edge_certificate (p:=p) hb hq hu hv).2.1 hf
    rw [present_image] at h
    exact ⟨x,hx,h⟩
  rintro ⟨x,_,hx⟩
  cases h : edgeCheck b p q U V with
  | false => rfl
  | true =>
    have ht := (residual_correct _ _).mp h
    have hs := (residual_iff _ _).mpr ((integer_criterion _ _).mp ht)
    exact False.elim (((quad_nonneg hs.isHermitian).mp hs x).not_gt hx)

end BoundaryDomains.Bounds.Schur
