import Theoretical.Inverse.PlateauOrders.WindowOrientation
import Paper.Inverse.Realization.PlateauSlope

/-! # The positive-window slopes for both charges on the same simple graph -/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology Real
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {E : V → V → Prop} {i : Aggregation}
  {d n l : ℕ} {P : Table V d} {Q : Table V n} {x z q δ a b t : ℝ}

theorem graph_slope (hδ : 0 < δ) (hq : q < Fintype.card V)
    (he : ∀ z, 0 < z → z ≤ δ → envelope .complex G.Adj z = q) :
    ∃ E : V → V → Prop, (∀ u v, G.Adj u v ↔ E u v ∨ E v u) ∧
      (∀ u v, E u v → ¬ E v u) ∧ (edges E).card = G.edgeFinset.card ∧
      (∀ F z, envelope F E z = envelope F G.Adj z) ∧
      fee .worst E = 1 ∧ fee .total E = G.edgeFinset.card ∧
      ∀ i, 0 < fee i E ∧ ((Fintype.card V:ℝ)-q)/fee i E ≤ slope i E q ∧
        slope i E q ≤ (G.edgeFinset.card:ℝ) / (fee i E * δ^2) ∧
        Tendsto (fun x => (value i E x-q)/x) (𝓝[>] 0) (𝓝 (slope i E q)) ∧
        ∀ x, 0 < x → q < value i E x := by
  obtain ⟨R,hs,hu,hc⟩ := orientation_count G
  have hv (F : Coeff) (z : ℝ) : envelope F R z = envelope F G.Adj z := by
    rw [envelope,orientation_spectrum hs]
    rfl
  refine ⟨R,hs,hu,hc,hv,rfl,congrArg Nat.cast hc,fun j => ?_⟩
  rw [← hc]
  exact (slope_at_plateau hδ hq (fun z hz ht => (hv _ z).trans (he z hz ht)) j).2

end BoundaryDomains.Plateau
