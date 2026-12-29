import Statement.Foundations.GroupProgram.GroupLists
import Theoretical.Foundations.GroupWitness.ExactCharges
import Paper.Foundations.Groups.HalfAssignment

/-! # A minimum of one half for the unweighted short program -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

theorem first_floor (F : Coeff) (hd : 0 < d) :
    1/2 ≤ price F firstProgram d 0 := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨X,hx,he⟩ := price_attained F firstProgram d 0
  have hz : target X ∈ unitary (Sq d) := (hx _).1
  have h := recovery_loss 1 (show (mainWord Order).length = 718+2 from main_length _) hx
  rw [first_cost] at h
  have hu : d ≤ 2 * numerator firstProgram 0 X :=
    (first_loss (read_links hx) hz).trans (Nat.mul_le_mul_left _ h)
  rw [← he,div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
  exact_mod_cast hu

theorem first_price :
    ∃ d, 0 < d ∧ price .complex firstProgram d 0 = 1/2 := by
  obtain ⟨d,hd,T,U,V,Z,h,hT,hU,hV,_,hu,hz,_,_,he⟩ := half_minimum
  have hp : 0 < d+d := Nat.add_pos_left (Nat.pos_of_ne_zero hd.out) _
  have hr := price_from_tables 1 1
    (show (mainWord Order).length = 718+2 from main_length _) h hT hU hV hu hz
  rw [first_cost] at hr
  refine ⟨d+d,hp,le_antisymm (hr.trans ?_) (first_floor _ hp)⟩
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp) (by norm_num),one_mul,mul_comm]
  exact_mod_cast he.le

theorem first_best : best .complex firstProgram 0 = 1/2 := by
  obtain ⟨d,hd,he⟩ := first_price
  exact ((best_le .complex firstProgram 0 hd).trans_eq he).antisymm
    (le_best fun _ hd => first_floor .complex hd)

end BoundaryDomains.RootTable
