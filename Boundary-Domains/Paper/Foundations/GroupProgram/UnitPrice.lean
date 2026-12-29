import Statement.Foundations.GroupProgram.GroupLists
import Theoretical.Foundations.GroupWitness.ExactCharges
import Paper.Foundations.Groups.RootWord

/-! # The repeated short program has exact price one at every positive order -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

theorem unit_lower {X : BoundaryDomains.Table (Register 2 718) d}
    (hx : Feasible F X) (hd : 0 < d) :
    d ≤ numerator unitProgram 0 X := by
  let : NeZero d := ⟨hd.ne'⟩
  have hz : target X ∈ unitary (Sq d) := (hx _).1
  have h := recovery_loss unitCopies (show (mainWord Order).length = 718+2 from
    main_length _) hx
  rw [unitCopies,weight_cost] at h
  exact (unit_loss (read_links hx) (read_identity hx _) (read_identity hx _)
    (read_identity hx _) hz).trans h

theorem unit_price (hd : 0 < d) :
    price .complex unitProgram d 0 = 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨T,U,V,Z,h,hT,hU,hV,hu,hz,he,_⟩ := exact_minimum (d := d)
    have hr := price_from_tables unitCopies 2
      (show (mainWord Order).length = 718+2 from main_length _) h hT hU hV hu hz
    rw [unitCopies,weight_cost,he,div_self (by positivity)] at hr
    exact hr
  · obtain ⟨X,hx,he⟩ := price_attained .complex unitProgram d 0
    rw [← he,le_div_iff₀ (by positivity),one_mul]
    exact Nat.cast_le.mpr (unit_lower hx hd)

end BoundaryDomains.RootTable
