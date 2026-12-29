import Theoretical.Bounds.WorstCase.FreshPoints
import Theoretical.Bounds.WorstCase.Isolates

/-! # Monotonicity of the obstruction under adjoining unused labels -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

variable [Fintype V]

theorem gram_enlargement (A : Test V s Δ) (X : Frames K d (fun _ : V => R))
    (h : Ortho X) (v₀ : V) (hn : Fintype.card V ≤ n) (hs : 1 ≤ s) (hR : 1 ≤ R) (he : 0 ≤ ε) :
    ∃ m ∈ gramValues K s Δ n R ε, gramCost A X ε ≤ m := by
  let l := n - Fintype.card V
  obtain ⟨B,hB,hf,-⟩ := add_isolates A (Fin l) hs
  let Z : Frames K d (fun _ : V ⊕ Fin l => R) := Sum.elim X (fun _ => X v₀)
  have hz : Ortho Z := by
    rintro (v|w)
    · exact h v
    · exact h v₀
  refine ⟨gramCost B Z ε,⟨_,inferInstance,B,d,_,Z,?_,fun _ => ⟨hR,le_rfl⟩,hz,rfl⟩,?_⟩
  · simp only [Fintype.card_sum,Fintype.card_fin,l]
    omega
  obtain ⟨Y,hY,ht⟩ := gram_attained B hz he
  refine GramFits.cost (Y := fun v => Y (.inl v)) ⟨fun v => hY (.inl v),?_⟩
  intro u v hv
  have ht' := ht (.inl u) (.inl v) ((hB u v).mpr hv)
  rw [hf] at ht'
  exact ht'

theorem metric_enlargement (A : Test V s Δ) (X : V → Block ℝ d 1) (h : Aspect X Φ)
    (hr : ∀ v, 1 ≤ energy (X v)+1/2 ∧ energy (X v)+1/2 ≤ Φ^2) (hp : 1 < Φ)
    (hn : Fintype.card V ≤ n) (hs : 1 ≤ s) (he : 0 ≤ ε) :
    ∃ m ∈ metricValues s Δ n Φ ε, metricCost A X ε ≤ m := by
  let l := n - Fintype.card V
  obtain ⟨B,hB,hf,-⟩ := add_isolates A (Fin l) hs
  obtain ⟨m,Z,hz,hz'⟩ := fresh_table l X h hr hp
  refine ⟨metricCost B Z ε,⟨_,inferInstance,B,m,Z,?_,hz,rfl⟩,?_⟩
  · simp only [Fintype.card_sum,Fintype.card_fin,l]
    omega
  obtain ⟨Y,hY⟩ := metric_attained B Z he
  apply MetricFits.cost (Y := fun v => Y (.inl v))
  intro u v hv
  have ht := hY (.inl u) (.inl v) ((hB u v).mpr hv)
  rw [hf,hz'] at ht
  exact ht

end BoundaryDomains.Bounds.Worst
