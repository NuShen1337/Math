import Theoretical.Inverse.RankIdeal.RankStar
import Theoretical.Inverse.Estimates.GaugePolar

/-! # Unitary lifting in rank distance with no norm bound on the lift -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem unit_lift {D : Tower} {X : D.Space} (hx : X ∈ unitary D.Space) :
    ∃ U : D.Rows, D.reduce U = X ∧ ∀ i, U i ∈ unitary (Square (D.ord i)) := by
  obtain ⟨A,rfl⟩ := reduce_onto D X
  have hz : D.null (star A*A-1) := by
    apply (reduce_zero _ _).mp
    rw [map_sub,map_mul,map_one,← reduce_star,(Unitary.mem_iff.mp hx).1,sub_self]
  choose V Z _ he using fun i => Gauge.polar_factors (A i)
  let U : D.Rows := fun i => (V i).val
  refine ⟨U,Eq.symm ((reduce_eq _ _ _).mpr ?_),fun i => (V i).property⟩
  have h : A-U = U*(star A*A-1)*Z := funext he
  rw [h]
  exact (hz.left U).right Z

end BoundaryDomains.RankRing
