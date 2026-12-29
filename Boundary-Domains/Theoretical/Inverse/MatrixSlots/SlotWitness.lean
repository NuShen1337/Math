import Theoretical.Inverse.MatrixSlots.FixedEntry
import Theoretical.Inverse.MatrixSlots.CornerNorm

/-! # Simultaneous witnesses for every vertex -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem install_slots (q : I → ℕ) (hl : ∀ v, q v ≤ k)
    (P : Table I d) (hp : ∀ v, IsProjection (P v) ∧ q v*d ≤ k*(P v).rank) :
    ∃ T : Table (GateVar I k) d, Feasible .complex T ∧ selection T = P ∧
      (∀ v, (signs T v)ᴴ = signs T v) ∧
      (∀ v, (slotMatrix T v)ᴴ*slotMatrix T v=zone (Square d) k (q v)) ∧
      (∀ v, repeatSlot k (P v)*slotMatrix T v=slotMatrix T v) := by
  choose U hu X hx hy hz using fun v => slot_units (hp v).1 (hl v) (hp v).2
  let T : Table (GateVar I k) d := Sum.elim (fun v => Residual.reflect (P v))
    fun p => U p.1 p.2.1 p.2.2.1 p.2.2.2
  have hm (v : I) : slotMatrix T v = X v := Matrix.ext (hz v)
  refine ⟨T,?_,funext fun v => sign_reflect (P v),fun v => self_reflect (hp v).1,?_,?_⟩
  · rintro (v|⟨v,i,j,b⟩)
    · exact ⟨Residual.reflect_unitary (hp v).1,fun _ _ => trivial⟩
    · exact hu v i j b
  · intro v
    rw [hm,hx]
  · intro v
    rw [hm,hy]

end BoundaryDomains.RankRing
