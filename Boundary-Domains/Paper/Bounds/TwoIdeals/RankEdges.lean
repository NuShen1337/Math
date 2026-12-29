import Paper.Bounds.TwoIdeals.EdgeNull

/-! # Exact finite repairs and preservation of the limiting score -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

open Loss Plateau
variable {V : Type} [Fintype V] {E : V → V → Prop}
  {Y : ∀ i : D.index, Table V (D.ord i)} {s : ℝ}

theorem rank_criterion (E : V → V → Prop) (Y : ∀ i : D.index, Table V (D.ord i)) :
    Tendsto (fun i => price E (Y i)) (D.ω : Filter D.index) (𝓝 0) ↔
      ∀ u v, E u v → D.null (fun i => Y i u * Y i v) := by
  exact edge_limits E (fun i e => ((Y i e.1 * Y i e.2).rank:ℝ) / D.ord i)
    (fun _ _ => by positivity)

theorem same_order_repair {d : ℕ} (E : V → V → Prop) (P : Table V d)
    (hp : ∀ v, IsProjection (P v)) :
    ∃ Q : Table V d, Fits .complex E 0 Q ∧
      score P - price E P ≤ score Q ∧ score Q ≤ score P := by
  obtain ⟨Q,hq,hs,ht⟩ := spectral_repair E P hp (z := 0) le_rfl
  refine ⟨Q,hq,?_,?_⟩
  · rw [sub_le_iff_le_add,price_eq,score,score,← add_div,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)
  · have h (v) : (Q v).rank ≤ (P v).rank := by
      simpa [hs v] using rank_mul_le_left (P v) (Q v)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Finset.sum_le_sum fun v _ => h v)) (by positivity)

theorem rank_limit (hY : ∀ i v, IsProjection (Y i v))
    (he : ∀ u v, E u v → D.null (fun i => Y i u * Y i v))
    (hs : Tendsto (fun i => score (Y i)) (D.ω : Filter D.index) (𝓝 s)) :
    s ≤ strict .complex E ∧
      ∃ Q : ∀ i : D.index, Table V (D.ord i), (∀ i, Fits .complex E 0 (Q i)) ∧
        Tendsto (fun i => score (Q i)) (D.ω : Filter D.index) (𝓝 s) := by
  choose Q hq hl hu using fun i => same_order_repair E (Y i) (hY i)
  have ht := hs.sub ((rank_criterion E Y).mpr he)
  rw [sub_zero] at ht
  have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le ht hs hl hu
  exact ⟨le_of_tendsto hh (Eventually.of_forall fun i => (hq i).le_envelope (D.pos i)),
    Q,hq,hh⟩

end BoundaryDomains.Bounds.TwoIdeals
