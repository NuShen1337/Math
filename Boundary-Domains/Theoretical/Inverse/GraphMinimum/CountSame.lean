import Theoretical.Inverse.GraphMinimum.FlipProduct

/-! # The two realizations have one vertex bill -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem rent_equal [Fintype I] {T : Table (I × Bool) d}
    (ht : Feasible .complex T) (hz : 0 ≤ z) :
    rent (reflected T) z = rent (direct T) z := by
  apply sum_congr rfl
  intro i _
  rw [reflected,half_transport (ht (i,true)).1,count_transport (ht (i,true)).1 _ hz]
  rfl

theorem reflected_feasible {T : Table (I × Bool) d} (ht : Feasible .complex T) :
    Feasible .complex (reflected T) := by
  intro v
  have hv := (ht (v,true)).1
  refine ⟨?_,fun _ _ => trivial⟩
  have hh : star (T (v,true)) ∈ unitary (Square d) := by
    obtain ⟨h₁,h₂⟩ := Unitary.mem_iff.mp hv
    rw [Unitary.mem_iff,star_star]
    exact ⟨h₂,h₁⟩
  exact mul_mem (mul_mem hv (ht (v,false)).1) hh

end BoundaryDomains.Minimum
