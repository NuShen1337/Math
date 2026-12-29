import Theoretical.Inverse.JointSlack.LogSandwich
import Paper.Inverse.Assembly.Assembly

/-! # The double-log limit uses the minimum in the original coefficient field -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem read_exponent (hc : 0 < c) (hC : 0 < C) (ha : 0 ≤ α)
    (h : ∀ᶠ z : ℝ in 𝓝[>] 0, ∃ d, Minimum F E z a d ∧
      c*z^(-α) ≤ log d ∧ log d ≤ C*z^(-α)) :
    Tendsto (fun z => log (log (exp 1 + Phase.leastOrder F E a z)) / log (1/z))
      (𝓝[>] 0) (𝓝 α) := by
  apply nested_limit hc hC ha
  filter_upwards [h] with z hz
  obtain ⟨d,hd,hlo,hhi⟩ := hz
  rw [Phase.leastOrder,hd.eq_cost,ENat.toNat_natCast]
  exact ⟨hd.hit.1,hlo,hhi⟩

end BoundaryDomains.Joint
