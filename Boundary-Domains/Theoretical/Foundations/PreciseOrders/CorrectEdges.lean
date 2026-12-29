import Theoretical.Foundations.Tables.Repair
import Theoretical.Foundations.SingleCharge.EdgeOrientation

/-! # Only the ranks at the chosen oriented edges enter the repair cost -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ENat

variable {V : Type*} {E : V → V → Prop} {d b c : ℕ}
variable {z ε t : ℝ} {P Q : Square d} {F : Coeff}

theorem correct_edges [Fintype V] {G : SimpleGraph V}
    (he : ∀ u v, G.Adj u v ↔ E u v ∨ E v u)
    (P : Table V d) (hp : ∀ v, IsProjection (P v))
    (B : V → V → Square d) (hb : ∀ u v, E u v → ‖P u * P v - B u v‖ ≤ z) :
    ∃ Q : Table V d, Fits .complex G.Adj z Q ∧ (∀ v, P v * Q v = Q v) ∧
      totalRank P ≤ totalRank Q + ∑ v, ∑ u, if E u v then (B u v).rank else 0 := by
  let C (u v : V) := if E u v then B u v else 0
  have hc (u v : V) (h : E u v) : ‖P u * P v - C u v‖ ≤ z := by
    simpa only [C,ite_eq_left h] using hb u v h
  obtain ⟨Q,hQ,hle,hr⟩ := repair P hp C hc
  refine ⟨Q,(Pricing.same_fits he _ _ _).mp hQ,hle,?_⟩
  have heq (u v : V) : (C u v).rank = if E u v then (B u v).rank else 0 := by
    by_cases h : E u v <;> simp [C,h]
  simpa only [heq] using hr

end BoundaryDomains.OrderAudit
