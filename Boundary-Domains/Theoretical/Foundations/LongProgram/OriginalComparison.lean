import Theoretical.Foundations.LongProgram.OriginalCharge
import Theoretical.Foundations.LongProgram.FieldAssignment

/-! # Equality of the unshortened and shortened minima at the same order -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms LocalRepair RankCost Matrix Program Short Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

theorem original_restored (a b : ℕ) (hw : (mainWord Order).length = 718+2)
    {X : BoundaryDomains.Table OriginalVar d} (hx : Feasible F X) :
    ∃ Y : BoundaryDomains.Table (Register b 718) d, Feasible F Y ∧
      numerator (mainTests a b) 0 Y = numerator (originalTests a b) 0 X := by
  have h : Feasible F (fun i : Register b 718 => X (originalPort i)) := fun i => hx _
  refine ⟨_,restored_assignment h (mainWord Order),?_⟩
  refine (assigned_price a b hw (read_links h) (read_identity h _) (read_identity h _)
    (read_identity h _) (original_unitaries h) _).trans ?_
  exact (original_numerator a b hx).symm

theorem original_comparison (F : Coeff) (a b d : ℕ) (hw : (mainWord Order).length = 718+2) :
    price F (originalTests a b) d 0 = price F (mainTests a b) d 0 := by
  apply le_antisymm
  · obtain ⟨Y,hy,he⟩ := price_attained F (mainTests a b) d 0
    have h : Feasible F (Y ∘ originalChoice b 718) := fun _ => hy _
    rw [← he]
    exact (price_le _ _ h).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (original_recovery a hw hy)) (Nat.cast_nonneg _))
  · obtain ⟨X,hx,he⟩ := price_attained F (originalTests a b) d 0
    obtain ⟨Y,hy,hy'⟩ := original_restored a b hw hx
    rw [← he,← hy']
    exact price_le _ _ hy

end BoundaryDomains.RootTable
