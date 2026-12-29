import Paper.Bounds.WorstCase.TwoScales

/-! # Finite maxima over inputs of unbounded ambient dimension -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

theorem real_values (hR : 1 ≤ R) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (h : m ∈ gramValues ℝ s Δ n R ε) :
    (m:ℝ) ≤ gramConstant s Δ * R * scale n ε := by
  obtain ⟨V,hV,A,d,r,X,rfl,hx,hy,rfl⟩ := h
  have hr := fun v => (hx v).2
  exact gram_scale (real_exact A hy hr he) hy hr hR he he'

theorem complex_values (hR : 1 ≤ R) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (h : m ∈ gramValues ℂ s Δ n R ε) :
    (m:ℝ) ≤ gramConstant s Δ * R * scale n ε := by
  obtain ⟨V,hV,A,d,r,X,rfl,hx,hy,rfl⟩ := h
  have hr := fun v => (hx v).2
  exact gram_scale (complex_exact A hy hr he) hy hr hR he he'

theorem metric_values (hp : 0 < Φ) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (h : m ∈ metricValues s Δ n Φ ε) :
    (m:ℝ) ≤ metricConstant s Δ Φ * scale n ε := by
  obtain ⟨V,hV,A,d,X,rfl,hx,rfl⟩ := h
  exact metric_scale hx hp he he'

theorem maximum_sandwich {S : Set ℕ} {a b : ℝ}
    (hi : ∀ m ∈ S, (m:ℝ) ≤ b) (lo : ∃ m ∈ S, a ≤ (m:ℝ)) :
    sSup S ∈ S ∧ a ≤ (↑(sSup S : ℕ) : ℝ) ∧ (↑(sSup S : ℕ) : ℝ) ≤ b := by
  obtain ⟨m,hm,hl⟩ := lo
  have hb : BddAbove S := ⟨⌊b⌋₊,fun t ht => Nat.le_floor (hi t ht)⟩
  have ha := Nat.sSup_mem ⟨m,hm⟩ hb
  exact ⟨ha,hl.trans (Nat.cast_le.mpr (le_csSup hb hm)),hi _ ha⟩

end BoundaryDomains.Bounds.Worst
