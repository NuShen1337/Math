import Statement.Inverse.GraphMinimum.FiberRelation
import Theoretical.Foundations.Clipping.UnionWindows

/-! # A common multiple suffices for two prescribed graph scores -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem common_order [Fintype V] [Fintype W] (hz : 0 ≤ z)
    (hg : x < envelope .complex G z) (hh : x < envelope .complex H z) :
    ∃ d, 0 < d ∧ x ≤ min (optimum .complex G d z) (optimum .complex H d z) := by
  obtain ⟨a,ha,P,hp,h₁⟩ := witness_below_envelope hz hg
  obtain ⟨b,hb,Q,hq,h₂⟩ := witness_below_envelope hz hh
  have hd := Nat.mul_pos ha hb
  exact ⟨a*b,hd,le_min
    ((h₁.trans hp.le_optimum).trans (optimum_multiple _ _ hz ha hd (dvd_mul_right _ _)))
    ((h₂.trans hq.le_optimum).trans (optimum_multiple _ _ hz hb hd (dvd_mul_left _ _)))⟩

end BoundaryDomains.Minimum
