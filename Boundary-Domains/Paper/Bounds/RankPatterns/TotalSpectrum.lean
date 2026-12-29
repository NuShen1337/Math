import Theoretical.Bounds.RankPatterns.TupleEnvelope
import Theoretical.Foundations.Tables.DirectSum

/-! # All integer column totals up to the maximum occur -/

noncomputable section
namespace BoundaryDomains.Bounds.Patterns

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} {F : Coeff} {E : V → V → Prop}
  {d n : ℕ} {P Q : Table V d} {A : Square d} {z w : ℝ} {r s : V → ℕ}

variable [Fintype V]

theorem totals (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    {m | ∃ P : Table V d, Fits F E z P ∧ totalRank P = m} = Set.Iic (peakRank F E z d) := by
  ext m
  constructor
  · rintro ⟨P,hP,rfl⟩
    exact hP.le_peakRank
  · intro hm
    obtain ⟨P,hP,hp⟩ := peakRank_attained F E d hz
    have ht : m ≤ totalRank P := by rw [hp]; exact hm
    obtain ⟨s,⟨Q,hQ,hq⟩,hs⟩ := below_total
      (show (fun i => (P i).rank) ∈ feasible F E d z from ⟨P,hP,fun _ => rfl⟩) ht
    exact ⟨Q,hQ,by simpa [totalRank,hq] using hs⟩

theorem optimum_total (F : Coeff) (E : V → V → Prop) (hd : 0 < d) (hz : 0 ≤ z) :
    {m : ℕ | ∃ P : Table V d, Fits F E z P ∧ totalRank P = m} =
      {m : ℕ | (m:ℝ) ≤ d*optimum F E d z} := by
  rw [totals F E d hz,optimum_eq_peakRank F E d hz,
    mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
  ext m
  simp

end BoundaryDomains.Bounds.Patterns
