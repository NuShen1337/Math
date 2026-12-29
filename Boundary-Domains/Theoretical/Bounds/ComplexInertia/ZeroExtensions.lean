import Theoretical.Bounds.ComplexInertia.DropTarget
import Theoretical.Bounds.ComplexInertia.CornerRemoval
import Theoretical.Bounds.ComplexInertia.TestSupport
import Theoretical.Bounds.ComplexInertia.IndependentCounts

/-! # Agreement on the reduced real spaces and on independent complex blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

variable [Fintype V]

theorem actual_inertia (hS : ∀ i j, E i j → E j i) (hi : Uᴴ*U = 1)
    (W : Frames ℂ d r) (p : ℝ) :
    positiveIndex (Z:=↥(pairedSpace E r)) (difference (X:=Herm n)
      (Y:=↥(outerSpace U)) (Z:=↥(pairedSpace E r))
      ((firstMap E U W).codRestrict (pairedSpace E r) (first_target hS U W))
      (((secondMap E U W).domRestrict (outerSpace U)).codRestrict
        (pairedSpace E r) (second_target hS U W)) p) =
    finrank ℂ (complexPositive (complexDifference (firstMap E U W) (secondMap E U W) p)) := by
  have hv : ∀ y ∈ LinearMap.range (cornerCode U), secondMap E U W y = 0 := by
    rintro _ ⟨x,rfl⟩
    exact complementary_zero hi x
  rw [independent_inertia hS]
  refine (drop_target (X:=Herm n) (Y:=↥(outerSpace U)) (Z:=EdgeSpace r)
    (S:=pairedSpace E r) (T:=firstMap E U W) (U:=(secondMap E U W).domRestrict (outerSpace U))
    (first_target hS U W) (second_target hS U W) p).trans ?_
  exact congrArg positiveIndex (drop_source hv (firstMap E U W) p)

end BoundaryDomains.Bounds.Budget
