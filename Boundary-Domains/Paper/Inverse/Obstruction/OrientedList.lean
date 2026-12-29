import Paper.Inverse.Obstruction.ObstructionList
import Theoretical.Inverse.PlateauOrders.WindowOrientation

/-! # One edge equation per edge, with no degree loss -/

noncomputable section
namespace BoundaryDomains.RankRing

open Filter Program Tracial
open scoped Classical

variable {I : Type}

theorem oriented_obstruction [Fintype I] {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop)
    (G : SimpleGraph I) :
    ∃ E : I → I → Prop, (∀ u v, G.Adj u v ↔ E u v ∨ E v u) ∧
      (∀ u v, E u v → ¬ E v u) ∧ (Plateau.edges E).card = G.edgeFinset.card ∧
      ∀ (P : I → Product w), (∀ v, star (P v) = P v ∧ P v * P v = P v) →
        (∀ u v, G.Adj u v → P u * P v = 0) →
        ∀ (q : I → ℕ) (k : ℕ), 0 < k → (∀ v, (q v : ℝ) / k ≤ (tau w (P v)).re) →
          Nonempty (HSModel .complex (gateChecks E q k)) ∧
          ∀ d : ℕ, 0 < d →
            (∑ v, (q v : ℝ) / k) - price .complex (gateChecks E q k) d 0 ≤
              optimum .complex G.Adj d 0 := by
  obtain ⟨E,hs,ha,hc⟩ := Plateau.orientation_count G
  refine ⟨E,hs,ha,hc,fun P hp hg q k hk he => ?_⟩
  have hedges (u v : I) (huv : E u v) := hg u v ((hs u v).mpr (Or.inl huv))
  obtain ⟨hm,hr⟩ := finite_obstruction hw E P hp hedges q hk he
  refine ⟨hm,fun d hd => ?_⟩
  rw [← Plateau.orientation_optimum hs]
  simpa using hr d hd 0

end BoundaryDomains.RankRing
