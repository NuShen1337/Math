import Theoretical.Inverse.GraphMinimum.ReflectedPair
import Theoretical.Inverse.Allocation.TransportPair

/-! # Transporting the reflected matrices without changing the order -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem realize_slots {P Q : Table I d}
    (hp : ∀ i, IsProjection (P i)) (hq : ∀ i, IsProjection (Q i))
    (he : ∀ i, (P i).rank = (Q i).rank) :
    ∃ T : Table (I × Bool) d, Feasible .complex T ∧
      direct T = (fun i => Residual.reflect (P i)) ∧
      reflected T = (fun i => Residual.reflect (Q i)) := by
  choose U hu hv using fun i => unitary_pair (hp i) (hq i) (he i)
  let T : Table (I × Bool) d := fun p => if p.2 then U p.1 else Residual.reflect (P p.1)
  refine ⟨T,?_,rfl,?_⟩
  · rintro ⟨i,_|_⟩
    · exact ⟨Residual.reflect_unitary (hp i),fun _ _ => trivial⟩
    · exact ⟨hu i,fun _ _ => trivial⟩
  · funext i
    change U i * Residual.reflect (P i) * (U i)ᴴ = _
    rw [reflected_conjugate (hu i),hv]

end BoundaryDomains.Minimum
