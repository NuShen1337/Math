import Theoretical.Foundations.GameRepair.ReducedClique
import Theoretical.Foundations.GameRepair.OrthogonalCost

/-! # The restored answers stay orthogonal to the block removed first -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable {s : Finset I} {i : I} {M N L : Table I d}

theorem Recovery.disjoint (hr : Recovery s N L ε)
    (hx : ∀ j ∈ s, ImageOf (M i) (M j) (N j) z) :
    ∀ j ∈ s, M i * L j = 0 := by
  exact hr.span (M i) (fun j hj => (hx j hj).orth)

theorem Recovery.extend_cost (hr : Recovery s N L ε) (hM : Controlled (insert i s) M z)
    (hx : ∀ j ∈ s, ImageOf (M i) (M j) (N j) z) (j) (hj : j ∈ s) :
    ‖(1-L j)*M j‖^2 ≤ z^2+ε := by
  exact (hx j hj).accumulated (hM.proj _ (mem_insert_self _ _))
    (hM.proj j (mem_insert_of_mem hj)) (hr.disjoint hx j hj) (hr.proj j hj) (hr.error j hj)

theorem Recovery.increase (hr : Recovery s M N ε) (he : ε ≤ r) : Recovery s M N r := by
  exact ⟨hr.proj,hr.orth,hr.ranks,fun i hi => (hr.error i hi).trans he,hr.span⟩

end BoundaryDomains.Saturation
