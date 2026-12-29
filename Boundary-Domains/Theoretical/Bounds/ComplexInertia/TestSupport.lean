import Theoretical.Bounds.SharpCharge.EdgeRange
import Theoretical.Bounds.ComplexInertia.CornerDimensions

/-! # Restriction to the physical edge blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

theorem actual_target (hS : ∀ i j, E i j → E j i)
    {A : Square d} (ha : Aᴴ = A) (W : Frames ℂ d r) :
    test E W A ∈ pairedSpace E r := by
  refine ⟨?_,pair_entry hS ha⟩
  intro i j he a b
  simp [test,he]

theorem outer_test (E : V → V → Prop) (U : Block ℂ d n)
    (W : Frames ℂ d r) (y : outerSpace U) :
    secondMap E U W y = test E W (unpack d y) := by
  change test E W (unpack d y - sandwich U (compress U (unpack d y))) = _
  rw [(outer_iff U y).mp y.property,map_zero,sub_zero]

theorem first_target (hS : ∀ i j, E i j → E j i) (U : Block ℂ d n)
    (W : Frames ℂ d r) (x : Herm n) : firstMap E U W x ∈ pairedSpace E r :=
  actual_target hS (sandwich_hermitian U (unpack_hermitian x)) W

theorem second_target (hS : ∀ i j, E i j → E j i) (U : Block ℂ d n)
    (W : Frames ℂ d r) (y : outerSpace U) :
    (secondMap E U W).domRestrict (outerSpace U) y ∈ pairedSpace E r := by
  rw [LinearMap.domRestrict_apply,outer_test]
  exact actual_target hS (unpack_hermitian (d:=d) y.val) W

end BoundaryDomains.Bounds.Budget
