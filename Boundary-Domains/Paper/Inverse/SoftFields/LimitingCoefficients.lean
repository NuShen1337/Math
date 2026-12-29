import Theoretical.Inverse.SoftFields.SimultaneousCosts

/-! # The limiting program price is independent of the field -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {V J : Type*} {s t : ℝ}
variable [Fintype J]

theorem limiting_invariant (F : Coeff) (L : J → Expr V) :
    limiting F L = limiting .complex L := by
  apply le_antisymm
  · refine limiting_le fun t ht =>
      le_trans ?_ (best_le_limiting .complex L (half_pos ht))
    exact le_best fun d hd => (best_le F L t (show 0 < d+d by omega)).trans
      (price_in_field F L hd (half_pos ht).le (half_lt_self ht))
  refine limiting_le fun t ht => le_trans ?_ (best_le_limiting F L ht)
  refine le_best fun d hd => (best_le .complex L t hd).trans ?_
  obtain ⟨X,hx,he⟩ := price_attained F L d t
  have hc : Feasible .complex X := fun v => ⟨(hx v).1,by simp [Coeff.admits]⟩
  exact (price_le L t hc).trans he.le

end BoundaryDomains.Program
