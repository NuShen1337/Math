import Theoretical.Inverse.KernelDecision.InvariantKernel

/-! # A noninvariant kernel already in order two -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Short Orbit
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

theorem diagonal_line :
    let U : Square 2 := !![1,0;0,-1]
    let V : Square 2 := !![0,1;1,0]
    let x : Fin 2 → ℂ := ![1,1]
    U ∈ unitary (Square 2) ∧ V ∈ unitary (Square 2) ∧ x ≠ 0 ∧
    (1-V)*ᵥx = 0 ∧ V*ᵥ(U*ᵥx) = -(U*ᵥx) ∧ (1-V)*ᵥ(U*ᵥx) ≠ 0 := by
  intro U V x
  have hu : Uᴴ*U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.mul_apply,Fin.sum_univ_two]
  have hv : Vᴴ*V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [V,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨⟨hu,mul_eq_one_comm.mp hu⟩,⟨hv,mul_eq_one_comm.mp hv⟩,?_,?_,?_,?_⟩
  · intro e
    have := congrFun e 0
    simp [x] at this
  · funext i
    fin_cases i <;> norm_num [V,x,mulVec,dotProduct,Fin.sum_univ_two]
  · funext i
    fin_cases i <;> norm_num [U,V,x,mulVec,dotProduct,Fin.sum_univ_two]
  · intro e
    have := congrFun e 0
    norm_num [U,V,x,mulVec,dotProduct,Fin.sum_univ_two] at this

end BoundaryDomains.KernelDecision
