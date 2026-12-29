import Paper.Inverse.CoupledSquares.ScoreRows
import Theoretical.Inverse.CoupledSquares.CrossCorners
import Paper.Inverse.SignRepair.ExactSigns

/-! # A full near packing forces divisibility without changing dimension -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

theorem small_tolerance (hr : 0 < r) (hz : 0 ≤ z) (ht : (r:ℝ)^2*z ≤ 1/1000000) :
    10*z < 1 := by
  have ha : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hb : 1 ≤ (r:ℝ)^2 := by nlinarith
  have hc := (le_mul_of_one_le_left hz hb).trans ht
  linarith

theorem full_divides (hr : 0 < r) (hd : 0 < d) (hz : 0 ≤ z)
    (ht : (r:ℝ)^2*z ≤ 1/1000000) {U : Table (Node r) d}
    (h : Fits F (graph r).Adj z U) (he : (quota r:ℝ) ≤ score U) : 4^r ∣ d := by
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨T,hT,hs⟩ := full_reading h hd hz (small_tolerance hr hz ht) he
  exact squared_divisibility hr hz ht (extracted hT hs hz)

theorem necessary_order (hr : 0 < r) (hd : 0 < d) (hz : 0 ≤ z)
    (ht : (r:ℝ)^2*z ≤ 1/1000000) (he : (quota r:ℝ) ≤ optimum F (graph r).Adj d z) :
    4^r ∣ d := by
  obtain ⟨U,hU,hf⟩ := optimum_attained F (graph r).Adj d hz
  exact full_divides hr hd hz ht hU (he.trans_eq hf.symm)

end BoundaryDomains.Coupled
