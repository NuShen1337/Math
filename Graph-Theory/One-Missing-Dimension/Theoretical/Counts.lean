import Theoretical.Clones
import Statement.Lists

/-! Size checks for the two concrete unweighted graphs. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem card_ref : Fintype.card Ref = 105 := by
  rw [Fintype.card_subtype]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem card_triangle : Fintype.card Triangle = 91 := by
  rw [Fintype.card_subtype]
  decide

theorem seven_copies : Fintype.card (Copy seven) = 23 := by
  rw [Fintype.card_sigma]
  decide

theorem twist_copies : Fintype.card (Copy twist) = 17 := by
  rw [Fintype.card_sigma]
  decide

theorem seven_weights : weights seven = 15 := by decide
theorem twist_weights : weights twist = 4 := by decide

theorem seven_counts : Fintype.card (Main seven) = 135 ∧ Fintype.card (Test seven) = 121 := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
    card_ref,card_triangle,seven_copies]
  decide

theorem twist_counts : Fintype.card (Main twist) = 125 ∧ Fintype.card (Test twist) = 112 := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
    card_ref,card_triangle,twist_copies]
  decide

theorem seven_panels : panels seven = 9267 := by
  rw [panels,seven_counts.1,seven_counts.2]

theorem twist_panels : panels twist = 8578 := by
  rw [panels,twist_counts.1,twist_counts.2]

theorem seven_Q : Q seven B = 9267000000000015 := by
  rw [Q,seven_panels,seven_weights]
  rfl

theorem twist_Q : Q twist B = 8578000000000004 := by
  rw [Q,twist_panels,twist_weights]
  rfl

theorem raw_seven : Fintype.card (Label seven) = 38417 := by
  rw [labels_card,seven_counts.1,seven_counts.2]
  decide

theorem order_G : Fintype.card (Vertex seven B) = 139005000000000225 := by
  rw [vertex_card,seven_Q]

theorem order_C : Fintype.card (Vertex twist B) = 128670000000000060 := by
  rw [vertex_card,twist_Q]

end Fifteen
end
