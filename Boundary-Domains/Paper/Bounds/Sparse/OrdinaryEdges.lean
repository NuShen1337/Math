import Paper.Bounds.Sparse.ClusterBuild

/-! # Ordinary edge counts in the scalar and weighted estimates -/

noncomputable section
namespace BoundaryDomains.Bounds

open Finset
open scoped Classical
variable {ι : Type*} {S : Finset ι} {T : Finset (ι × ι)} {h D C : ℝ}

section
variable [DecidableEq ι]

/-- The two endpoint indicators count a loop-free edge once at each end. -/
theorem incident_card (hne : ∀ e ∈ T, e.1 ≠ e.2) (i : ι) :
    ∑ e ∈ T, (mark {e.1} i + mark {e.2} i) =
      ((T.filter fun e => e.1 = i ∨ e.2 = i).card : ℝ) := by
  rw [← sum_boole]
  refine sum_congr rfl fun e he => ?_
  by_cases a : e.1 = i
  · have b : e.2 ≠ i := fun h => hne e he (a.trans h.symm)
    simp [mark, a, b, Ne.symm b]
  · by_cases b : e.2 = i
    · simp [mark, b, a, Ne.symm a]
    · simp [mark, a, b, Ne.symm a, Ne.symm b]

theorem crossing_card (T : Finset (ι × ι)) (U : Finset ι) :
    ∑ e ∈ T, |mark U e.1 - mark U e.2| =
      ((T.filter fun e => ¬ (e.1 ∈ U ↔ e.2 ∈ U)).card : ℝ) := by
  rw [← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  by_cases a : e.1 ∈ U <;> by_cases b : e.2 ∈ U <;> simp [mark, a, b]

/-- The degree bound alone gives the edge budget, also on an empty row. -/
theorem count_of_degree (hend : ∀ e ∈ T, e.1 ∈ S ∧ e.2 ∈ S)
    (hne : ∀ e ∈ T, e.1 ≠ e.2)
    (hdeg : ∀ i ∈ S, ((T.filter fun e => e.1 = i ∨ e.2 = i).card : ℝ) ≤ D) :
    2 * (T.card : ℝ) ≤ (S.card : ℝ) * D := by
  have one (i : ι) (hi : i ∈ S) : ∑ j ∈ S, mark {i} j = 1 := by
    simpa using mark_sum S i hi (fun _ => 1)
  calc
    2 * (T.card : ℝ) = ∑ _e ∈ T, (2 : ℝ) := by simp [mul_comm]
    _ = ∑ e ∈ T, ∑ j ∈ S, (mark {e.1} j + mark {e.2} j) := by
      refine sum_congr rfl fun e he => ?_
      rw [sum_add_distrib, one _ (hend e he).1, one _ (hend e he).2, one_add_one_eq_two]
    _ ≤ ∑ _j ∈ S, D := by
      rw [sum_comm]
      exact sum_le_sum fun i hi => (incident_card hne i).le.trans (hdeg i hi)
    _ = _ := by simp

theorem expansion_from_cuts (hh : 0 < h) (hD : 0 ≤ D)
    (hend : ∀ e ∈ T, e.1 ∈ S ∧ e.2 ∈ S) (hne : ∀ e ∈ T, e.1 ≠ e.2)
    (hdeg : ∀ i ∈ S, ((T.filter fun e => e.1 = i ∨ e.2 = i).card : ℝ) ≤ D)
    (hcut : ∀ U ⊆ S, 2 * U.card ≤ S.card →
      h * U.card ≤ ((T.filter fun e => ¬ (e.1 ∈ U ↔ e.2 ∈ U)).card : ℝ)) :
    Expansion S T h D := by
  refine ⟨hh, hD, hend, ?_, ?_⟩
  · exact fun i hi => (incident_card hne i).le.trans (hdeg i hi)
  · exact fun U hu ha => (hcut U hu ha).trans (crossing_card T U).ge

/-- III 6.2 in terms of the incident edge sets and the ordinary edge cuts.
One may choose either orientation independently for each edge. -/
theorem scalar_from_cuts (hh : 0 < h) (hD : 0 ≤ D)
    (hend : ∀ e ∈ T, e.1 ∈ S ∧ e.2 ∈ S) (hne : ∀ e ∈ T, e.1 ≠ e.2)
    (hdeg : ∀ i ∈ S, ((T.filter fun e => e.1 = i ∨ e.2 = i).card : ℝ) ≤ D)
    (hcut : ∀ U ⊆ S, 2 * U.card ≤ S.card →
      h * U.card ≤ ((T.filter fun e => ¬ (e.1 ∈ U ↔ e.2 ∈ U)).card : ℝ)) :
    Poincare S T (2 * D / h^2) := by
  exact (expansion_from_cuts hh hD hend hne hdeg hcut).poincare

end

/-- The finite construction supplies a single simple graph with the cut,
degree and scalar inequalities, even for zero or one vertex. -/
theorem scalar_graph {α : Type} [LinearOrder α] (A : Finset α) :
    ∃ E : Finset (α × α), (∀ e ∈ E, e.1 < e.2) ∧
      (∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A) ∧
      (∀ i ∈ A, ((E.filter fun e => e.1 = i ∨ e.2 = i).card : ℝ) ≤ 20) ∧
      (∀ U ⊆ A, 2 * U.card ≤ A.card →
        (1/10:ℝ) * U.card ≤ ((E.filter fun e => ¬ (e.1 ∈ U ↔ e.2 ∈ U)).card : ℝ)) ∧
      Poincare A E 4000 := by
  obtain ⟨E, ha, hx⟩ := Expanders.on_subset A
  have hne := fun e he => (ha e he).ne
  have hdeg := fun i hi => (incident_card hne i).ge.trans (hx.degree i hi)
  have hcut := fun U hu hu' => (hx.boundary U hu hu').trans (crossing_card E U).le
  refine ⟨E, ha, hx.endpoints, hdeg, hcut, ?_⟩
  convert scalar_from_cuts hx.positive hx.nonnegative hx.endpoints hne hdeg hcut using 1
  norm_num

/-- Empty and singleton rows impose no scalar condition. -/
theorem poincare_of_card_le_one (hS : S.card ≤ 1) (hc : 0 ≤ C) : Poincare S T C := by
  intro f
  have h : ∑ i ∈ S, (f i - (S.card:ℝ)⁻¹ * ∑ j ∈ S, f j)^2 = 0 := by
    rcases eq_or_lt_of_le hS with he | he
    · obtain ⟨i, rfl⟩ := card_eq_one.mp he
      simp
    · rw [card_eq_zero.mp (by omega : S.card = 0)]
      simp
  rw [h]
  exact mul_nonneg hc (sum_nonneg fun _ _ => sq_nonneg _)

end BoundaryDomains.Bounds
