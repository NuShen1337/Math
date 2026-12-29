import Statement.Bounds.MetricCuts.HighData
import Theoretical.Foundations.Tables.Optimality

/-! # Counting full columns under a dimension cap, including the zero level -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Spectral Unitary
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}

variable [Fintype V]

theorem count_cut {P : Table V n} (hp : Fits .complex E z P) {c : ℝ}
    (hr : ∀ i, (P i).rank = r i) (hc : 0 < n → optimum .complex E n z ≤ c) :
    ∑ i, (r i:ℝ) ≤ c * n := by
  have he : ∑ i, (r i:ℝ) = (totalRank P:ℝ) := by
    rw [totalRank,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by rw [hr i]
  rw [he]
  rcases Nat.eq_zero_or_pos n with h0|hn'
  · subst n
    have ht (i : V) : (P i).rank = 0 := Nat.eq_zero_of_le_zero
      (by simpa using (P i).rank_le_card_height)
    simp [totalRank,ht]
  have hl := hp.le_optimum.trans (hc hn')
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp hl

theorem window_ratio (hz : 0 < z) :
    Real.exp (-Real.log (1+1/z)) < 1 ∧
    Real.exp (-Real.log (1+1/z)) / (1-Real.exp (-Real.log (1+1/z))) = z := by
  have hh : (1:ℝ) < 1 + 1/z := by simpa using (by positivity : (0:ℝ) < 1/z)
  rw [Real.exp_neg,Real.exp_log (by positivity)]
  constructor
  · exact inv_lt_one_of_one_lt₀ hh
  have ht : 0 < 1 - (1+1/z)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hh)
  rw [div_eq_iff ht.ne']
  field_simp
  ring

end BoundaryDomains.Bounds.Flow
