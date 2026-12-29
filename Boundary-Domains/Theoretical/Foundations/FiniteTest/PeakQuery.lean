import Statement.Foundations.FiniteTest.OrderQuery
import Theoretical.Foundations.Tables.DirectSum

/-! # The integral grid turns threshold tests into an exact rational answer -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem value_eq (T : Graph) {d : ℕ} {z : ℚ} (hd : 0 < d) (hz : 0 ≤ z) :
    (value (T,d,z) : ℝ) = T.S d z := by
  have hz' : 0 ≤ (z : ℝ) := by exact_mod_cast hz
  simp only [Graph.S,value,peak,hd,hz,and_self,↓reduceIte,Rat.cast_div,Rat.cast_natCast,
    optimum_eq_peakRank _ _ _ hz']

theorem atRank_spec (p : Order) (k : ℕ) :
    query (atRank (p,k)) ↔ (0 < p.2.1 ∧ 0 ≤ p.2.2) ∧ k ≤ peak p := by
  rcases p with ⟨T,d,z⟩
  simp only [query,atRank,peak]
  by_cases h : 0 < d ∧ 0 ≤ z
  · obtain ⟨hd,hz⟩ := h
    have hz' : 0 ≤ (z : ℝ) := by exact_mod_cast hz
    simp only [Graph.S,hd,hz,true_and,Rat.cast_div,Rat.cast_natCast,
      optimum_eq_peakRank _ _ _ hz',↓reduceIte,div_le_div_iff_of_pos_right (show 0 < (d:ℝ) from Nat.cast_pos.mpr hd),
      Nat.cast_le]
  · exact ⟨fun e => (h ⟨e.1,e.2.1⟩).elim,fun e => (h e.1).elim⟩

theorem peak_spec (p : Order) (k : ℕ) :
    ((k = 0 ∨ query (atRank (p,k))) ∧ ¬query (atRank (p,k+1))) ↔ peak p = k := by
  rw [atRank_spec,atRank_spec]
  by_cases h : 0 < p.2.1 ∧ 0 ≤ p.2.2
  · simp only [h,true_and]
    omega
  · simp [peak,h,eq_comm]

end BoundaryDomains.FiniteTest
