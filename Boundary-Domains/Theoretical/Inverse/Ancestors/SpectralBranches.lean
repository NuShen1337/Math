import Theoretical.Inverse.MovingForms.MovingLower
import Theoretical.Inverse.MovingForms.MovingUpper
import Theoretical.Inverse.Clocks.ClockPair

/-! # Reading the two branch inequalities from the ordered block comparison -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem branches (hd : 0 < d) (hR : 0 ≤ R) (hR' : R ≤ 1) (hH : 0 ≤ H) (hH' : H ≤ 1)
    (W : unitary (Square (d+d))) (h : ‖blockError L.p L.q R H W‖ ≤ t) :
    ∃ a : ℕ → ℝ, (∀ i < d, a i ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i < d, a (i/2) ≤ L.slow (a i) + t) ∧
      (∀ i < d, L.fast (a i) ≤ a (i/2) + t) ∧
      1 ≤ a (d/2) + t := by
  obtain ⟨hl,hm,hu⟩ := clock_positive L.hq L.hp.le hR hR' hH hH'
  let hy := (hl.trans hm).posSemidef.isHermitian
  let hf := hl.posSemidef.isHermitian
  let a := fun i : ℕ => if hi : i < d then values hy ⟨i,hi⟩ else 0
  have he := block_comparison hy hl (hm.trans hu) hf W h
  refine ⟨a,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,?_⟩
  · rw [show a i = values hy ⟨i,hi⟩ by simp [a,hi]]
    exact value_window (hl.trans hm) hu _
  · have hk := (he ⟨i,by omega⟩).1
    rw [twiceList,fillOnes,dite_eq_left hi] at hk
    rw [show a i = values hy ⟨i,hi⟩ by simp [a,hi],
      show a (i/2) = values hy ⟨i/2,by omega⟩ by simp [a,show i/2 < d by omega]]
    exact hk.trans (add_le_add_left (L.upper_moving hR hR' hH hH' hy hf _) _)
  · have hk := (he ⟨i,by omega⟩).2
    rw [twiceList,fillOnes,dite_eq_left hi] at hk
    rw [show a i = values hy ⟨i,hi⟩ by simp [a,hi],
      show a (i/2) = values hy ⟨i/2,by omega⟩ by simp [a,show i/2 < d by omega]]
    exact (L.lower_moving hR hR' hH hH' hy hf _).trans hk
  · have hk := (he ⟨d,by omega⟩).2
    simpa [a,twiceList,fillOnes,show d/2 < d by omega] using hk

end BoundaryDomains.Clock.Curve
