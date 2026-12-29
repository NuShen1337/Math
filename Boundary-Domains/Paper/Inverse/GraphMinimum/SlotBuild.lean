import Paper.Inverse.GraphMinimum.ProjectionMirror
import Theoretical.Inverse.GraphMinimum.PairedCost
import Theoretical.Inverse.Programs.ProgramPrice

/-! # A pair of matching tables bounds the price at the stated window -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem price_slots [Fintype I] {E F : I → I → Prop} {P Q : Table I d}
    (hd : 0 < d) (hz : 0 ≤ z) (hp : Fits .complex E z P) (hq : Fits .complex F z Q)
    (he : ∀ i, (P i).rank = (Q i).rank) :
    price .complex (paired E F) d z ≤ (Fintype.card I:ℝ) - score P := by
  obtain ⟨T,ht,hu,hv⟩ := realize_slots hp.proj hq.proj he
  apply (price_le _ _ ht).trans
  rw [paired_cost _ _ _ hz,hu,hv,zero_edges hp,zero_edges hq,zero_add,add_zero,
    score,le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity : (0:ℝ)<d)]
  have h := rent_bound hp.proj hz
  rw [add_comm] at h
  exact_mod_cast h

end BoundaryDomains.Minimum
