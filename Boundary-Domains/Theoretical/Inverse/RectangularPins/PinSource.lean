import Theoretical.Inverse.RectangularPins.LowerProjection
import Theoretical.Inverse.RectangularPins.RoundSlotCounts
import Statement.Inverse.RectangularPins.PinData
import Theoretical.Inverse.Rectangular.RectangularComparison
import Theoretical.Inverse.Rectangular.RectangularCuts

/-! # Rectangular cut and support comparisons in one source factor -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  [Fintype I] [Fintype J]

theorem pin_source (F : FiniteFactor τ) (Z : Matrix I J R) {ε : ℝ} (he : 0 < ε)
    (hk : 2/ε < (k:ℝ)) :
    ∃ (l u : ℕ) (p : Pin I J R k l u),
      let s := mtrace τ p.support
      let t := mtrace τ p.cut
      Supports Z p.support ∧ Proj p.cut ∧ p.cut=p.back*Z ∧
      p.lowᴴ*p.low=1 ∧ copies k p.cut * p.low=p.low ∧
      p.highᴴ*p.high=copies k p.support ∧ s-t < ε/2 ∧
      l=⌊(k:ℝ)*t⌋₊ ∧ u=⌈(k:ℝ)*s⌉₊ ∧ l ≤ u ∧ u ≤ Fintype.card J*k ∧
      s-ε < (l:ℝ)/k ∧ (l:ℝ)/k ≤ s ∧ s ≤ (u:ℝ)/k ∧ (u:ℝ)/k < s+ε := by
  obtain ⟨P,hp,hc⟩ := normalSupportCuts R τ F I J Z
  obtain ⟨Y,hq,ht⟩ := hc _ (half_pos he)
  have hn := projection_trace_nonneg F hq
  have hs := mtrace_complement F hp.1 hq (by rw [Matrix.mul_assoc,hp.2.1])
  obtain ⟨_,hlu,huk,hl,hu,hr⟩ := slot_rounding hn hs (mtrace_bound F hp.1) he ht hk
  let l := ⌊(k:ℝ)*mtrace τ (Y*Z)⌋₊
  let u := ⌈(k:ℝ)*mtrace τ P⌉₊
  obtain ⟨L,hL,hL'⟩ := factorComparison R τ F (Fin l) (J × Fin k)
    1 (copies k (Y*Z)) (proj_one R _) (proj_copies hq k) (by
      rw [mtrace_one F,Fintype.card_fin,mtrace_copies]
      exact hl)
  obtain ⟨U,hU,_⟩ := factorComparison R τ F (J × Fin k) (Fin u)
    (copies k P) 1 (proj_copies hp.1 k) (proj_one R _) (by
      rw [mtrace_one F,Fintype.card_fin,mtrace_copies]
      exact hu)
  refine ⟨l,u,⟨P,Y*Z,Y,L,U⟩,hp,hq,rfl,hL,hL',hU,?_,rfl,rfl,hlu,huk,hr⟩
  exact sub_lt_iff_lt_add'.mpr ht

end BoundaryDomains.RankRing
