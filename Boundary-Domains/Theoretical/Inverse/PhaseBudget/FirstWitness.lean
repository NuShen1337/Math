import Statement.Inverse.PhaseBudget.CapOrders
import Theoretical.Foundations.Tables.Optimality

/-! # The least cost is a genuine physical order whenever the cap is reached -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

theorem window_cap (h : IsGreatest (spectrum F E z) q) (hz : 0 ≤ z) (hd : 0 < d) :
    optimum F E d z ≤ q := by
  obtain ⟨P,hp,he⟩ := optimum_attained F E d hz
  exact h.2 ⟨d,hd,P,hp,he⟩

theorem least_order_spec (h : IsGreatest (spectrum F E z) q) (hz : 0 ≤ z) :
    cost F E z q = (leastOrder F E q z : ℕ∞) ∧
      IsLeast {d : ℕ | 0 < d ∧ optimum F E d z = q} (leastOrder F E q z) := by
  obtain ⟨d,hd,P,hp,he⟩ := h.1
  have hs : ∃ d, Reaches F E z q d := ⟨d,hd,P,hp,he.ge⟩
  rw [leastOrder,cost,dite_eq_left hs,ENat.toNat_natCast]
  have hm := Nat.find_spec hs
  exact ⟨rfl,⟨hm.1,(window_cap h hz hm.1).antisymm ((reaches_iff hm.1 hz).mp hm)⟩,
    fun _ h' => Nat.find_min' hs ((reaches_iff h'.1 hz).mpr h'.2.ge)⟩

theorem witness_above_min (h : IsGreatest (spectrum F E z) q) (hz : 0 ≤ z)
    (hd : Reaches F E z q d) : leastOrder F E q z ≤ d := by
  rw [← ENat.natCast_le_natCast,← (least_order_spec h hz).1]
  exact hd.cost_le

end BoundaryDomains.Phase
