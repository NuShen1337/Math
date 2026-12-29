import Statement.Bounds.Flow.FlowData
import Theoretical.Bounds.Continuation.ContinuePath

/-! # Continuous differentiability of the vector field in unitary coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V]

theorem orbit_smooth (P : Table V d) (i : V) :
    ContDiff ℝ 1 (fun U : Table V d => orbit P U i) := by
  have hi : ContDiff ℝ 1 (fun U : Table V d => U i) := contDiff_apply ℝ (Square d) i
  have hc : ContDiff ℝ 1 (fun A : Square d => Aᴴ) :=
    (starL' ℝ : Square d ≃L[ℝ] Square d).contDiff
  exact (hi.mul (contDiff_const (c := P i))).mul (hc.comp hi)

theorem smooth_turn (P : Table V d) : ContDiff ℝ 1 (turn P) := by
  have hm : ContDiff ℝ 1 (fun U => mass (orbit P U)) :=
    ContDiff.sum (f := fun i U => orbit P U i) fun i _ => orbit_smooth P i
  apply contDiff_pi.mpr
  intro i
  have hi := orbit_smooth P i
  exact ((contDiff_const (c := (1/2:ℝ))).smul ((hi.mul hm).sub (hm.mul hi))).mul (contDiff_apply ℝ (Square d) i)

end BoundaryDomains.Bounds.Flow
