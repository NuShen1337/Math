import Theoretical.Inverse.DiagramInput.PrintedBound

/-! # The fixed error allowance also covers every question and certificate -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem game_charge {i l q : ℕ} {y : ℝ}
    (hn : n ≤ i+1) (hl : l ≤ i+1) (hq : q ≤ i+1) (hy : 0 ≤ y) :
    4*(l*y+(n*y+q*y+(n*n:ℕ)*y+(n*n:ℕ)*y)) ≤ 64^(i+1)*y := by
  have a : (n:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hn
  have b : (l:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hl
  have c : (q:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hq
  push_cast
  simp only [← add_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (printable_charge i)) hy
  have hv : (n:ℝ)*n ≤ ((i:ℝ)+1)^2 := by rw [pow_two]; gcongr
  nlinarith [show (0:ℝ) ≤ (i:ℝ)^3 by positivity]

end BoundaryDomains.Controller
