import Theoretical.Bounds.OrientedExamples.ReverseBound
import Theoretical.Bounds.OrientedExamples.ScalarWitness

/-! # Reversing a two-edge orientation changes the finite optimum -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
variable {H : Square 1} {D : Table (Fin 3) 1} {z : ℝ}

theorem orientation_gap :
    (∀ i j, i ∈ outward j ↔ j ∈ inward i) ∧
      value outward 1 (1/2) = 3 ∧ value inward 1 (1/2) = 2 := by
  refine ⟨reverse_star,?_,?_⟩
  · exact le_antisymm (csSup_le ⟨_,outward_witness⟩ (fun _ => outward_bound))
      (le_csSup ⟨_,fun _ => outward_bound⟩ outward_witness)
  · exact le_antisymm (csSup_le ⟨_,inward_witness⟩ (fun _ => inward_bound))
      (le_csSup ⟨_,fun _ => inward_bound⟩ inward_witness)

end BoundaryDomains.Bounds.Oriented
