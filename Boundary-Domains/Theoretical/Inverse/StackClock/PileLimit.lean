import Theoretical.Inverse.StackClock.PackedSequence

/-! # A boundary cost becomes negligible after division by the physical order -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem price_height (c : ℕ) (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ (c:ℝ) ≤ 2^n*r := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and (ht.eventually (eventually_ge_atTop
    ((c:ℝ)/r)))).exists
  exact ⟨n,hn,(div_le_iff₀ hr).mp h⟩

theorem divide_price {a b c : ℕ} (hd : 0 < d) (hc : (c:ℝ) ≤ 2^n*r)
    (h : a ≤ 2*size d n+b+c*d) (h' : (b:ℝ) ≤ size d n*(s+r)) :
    (a:ℝ)/size d n ≤ 2+s+r+r := by
  rw [div_le_iff₀ (by exact_mod_cast size_pos hd n : 0 < (size d n:ℝ))]
  have he : (a:ℝ) ≤ 2*size d n+b+c*(d:ℝ) := by exact_mod_cast h
  rw [size_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he h' ⊢
  linarith only [he,h',mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) d)]

end BoundaryDomains.Controller
