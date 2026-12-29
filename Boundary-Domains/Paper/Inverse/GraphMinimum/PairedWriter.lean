import Paper.Inverse.GraphMinimum.SlotBuild
import Theoretical.Inverse.Allocation.SplitWitness
import Theoretical.Foundations.Tables.Optimality

/-! # The common rank table attains the smaller of the two rewards -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem meet_write [Fintype V] [Fintype W] (G : V → V → Prop) (H : W → W → Prop)
    (hd : 0 < d) (hz : 0 ≤ z) :
    price .complex (meetList G H) d z ≤ (Fintype.card (V × W):ℝ) -
      min (optimum .complex G d z) (optimum .complex H d z) := by
  obtain ⟨P,hp,hs⟩ := optimum_attained .complex G d hz
  obtain ⟨Q,hq,ht⟩ := optimum_attained .complex H d hz
  obtain ⟨A,B,ha,hb,he,h⟩ := matched_slots hz hp hq
  apply (price_slots hd hz ha hb he).trans_eq
  rw [← hs,← ht,score,score,score,h,Nat.cast_min,
    min_div_div_right (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

end BoundaryDomains.Minimum
