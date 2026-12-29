import Statement.Bounds.Geometry.WorstData
import Theoretical.Bounds.Weights.Ports

/-! # Attainment of the least order, including empty tests and the zero window -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

theorem gram_attained (A : Test V s Δ) {X : Frames K d r} (hx : Ortho X) (he : 0 ≤ ε) :
    ∃ Y : Frames K (gramCost A X ε) r, GramFits A X Y ε := by
  have hs : {m | ∃ Y : Frames K m r, GramFits A X Y ε}.Nonempty :=
    ⟨d,X,hx,fun _ _ _ => ⟨fun _ => rfl,by rwa [sub_self,norm_zero]⟩⟩
  exact Nat.sInf_mem hs

theorem metric_attained (A : Test V s Δ) (X : V → Block ℝ d 1) (he : 0 ≤ ε) :
    ∃ Y : V → Block ℝ (metricCost A X ε) 1, MetricFits A X Y ε := by
  have hs : {m | ∃ Y : V → Block ℝ m 1, MetricFits A X Y ε}.Nonempty := by
    refine ⟨d,X,fun u v _ => ⟨fun _ => rfl,le_rfl,?_⟩⟩
    exact le_mul_of_one_le_left (energy_nonneg _) (by nlinarith)
  exact Nat.sInf_mem hs

theorem GramFits.cost {A : Test V s Δ} {X : Frames K d r} {Y : Frames K m r}
    (h : GramFits A X Y ε) : gramCost A X ε ≤ m := by
  exact Nat.sInf_le (show m ∈ {m | ∃ Y : Frames K m r, GramFits A X Y ε} from ⟨Y,h⟩)

theorem MetricFits.cost {A : Test V s Δ} {X : V → Block ℝ d 1} {Y : V → Block ℝ m 1}
    (h : MetricFits A X Y ε) : metricCost A X ε ≤ m := by
  exact Nat.sInf_le (show m ∈ {m | ∃ Y : V → Block ℝ m 1, MetricFits A X Y ε} from ⟨Y,h⟩)

theorem edge_list [Fintype V] [DecidableEq V] (A : Test V s Δ) :
    ∃ T : Finset (V × V), (∀ e, e ∈ T ↔ e.2 ∈ A.adj e.1) ∧
      (∀ v, (T.filter (fun a => a.1 = v)).card + (T.filter (fun a => a.2 = v)).card ≤ 2*Δ) ∧
      T.card ≤ Fintype.card V * Δ := by
  let T := univ.filter (fun e : V × V => e.2 ∈ A.adj e.1)
  have hm (e) : e ∈ T ↔ e.2 ∈ A.adj e.1 := by simp [T]
  have hl (v) : (T.filter (fun e => e.1 = v)).card ≤ Δ := by
    apply le_trans _ (A.degree v)
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨h,e⟩ := mem_filter.mp hp
      exact e ▸ (hm p).mp h
    · intro p hp q hq h
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
  have hr (v) : (T.filter (fun e => e.2 = v)).card ≤ Δ := by
    apply le_trans _ (A.degree v)
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨h,e⟩ := mem_filter.mp hp
      exact e ▸ A.symmetric _ _ ((hm p).mp h)
    · intro p hp q hq h
      exact Prod.ext h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  refine ⟨T,hm,fun v => (Nat.add_le_add (hl v) (hr v)).trans_eq (two_mul Δ).symm,?_⟩
  have h := sum_le_sum (s := univ) (fun v _ => hl v)
  rw [sum_card_fiberwise_eq_card_filter T univ Prod.fst] at h
  simpa using h

end BoundaryDomains.Bounds.Worst
