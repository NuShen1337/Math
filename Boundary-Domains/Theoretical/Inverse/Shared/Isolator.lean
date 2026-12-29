import Theoretical.Inverse.Shared.RootSlope

/-! # A rational interval for the one-sided polynomial test -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

theorem isolating_test (ha : IsAlgebraic ℚ x) (hl : 2 ≤ x) (hr : x < 3) :
    ∃ a : IntervalTest, Isolates a x := by
  obtain ⟨g,h₀,hd⟩ := oriented_polynomial ha
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (signed_neighborhood g h₀ hd)
  obtain ⟨l,hl₁,hl₂⟩ := exists_rat_btwn
    (show max (x-δ) 0 < x by rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn
    (show x < min (x+δ) 4 by rw [lt_min_iff]; constructor <;> linarith)
  obtain ⟨hd₁,hl₀⟩ := max_lt_iff.mp hl₁
  obtain ⟨hd₂,hr₀⟩ := lt_min_iff.mp hr₂
  have hs : ∀ y : ℝ, (l:ℝ) ≤ y → y ≤ r → dist y x < δ := by
    intro y hy hz
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  refine ⟨⟨l,r,g⟩,by exact_mod_cast hl₀,by exact_mod_cast hr₀.le,⟨hl₂,hr₁⟩,
    fun y h₁ h₂ => ?_,fun y h₁ h₂ => ?_⟩
  · exact (h (hs y h₁ (h₂.trans hr₁).le)).2.1 h₂
  · have he := h (hs y (hl₂.le.trans h₁) h₂)
    exact ⟨he.2.2 h₁,he.1.le⟩

end BoundaryDomains.Program
