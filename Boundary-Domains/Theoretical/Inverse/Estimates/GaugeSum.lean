import Theoretical.Inverse.Estimates.GaugePolar
import Theoretical.Inverse.Estimates.GaugeAlgebra
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Sums and two-factor comparisons in the three estimates -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Finset Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical MatrixOrder

variable {d m n p q : ℕ} {z δ L M : ℝ} {g : Kind} {X Y : Block ℂ m n}

open Forms

theorem zero (g : Kind) (d : ℕ) (z δ : ℝ) (m n : ℕ) :
    Estimate g d z δ 0 (0 : Block ℂ m n) := by
  cases g with
  | rank => simp [Estimate,weight]
  | frobenius => simp [Estimate,weight,Bounds.energy,Bounds.pair]
  | separate => exact ⟨0,by simp,by simp [weight]⟩

theorem Estimate.weaken (h : Estimate g d z δ L X) (hδ : 0 ≤ δ) (hz : 0 ≤ z)
    (hL : 0 ≤ L) (hM : L ≤ M) : Estimate g d z δ M X :=
  h.resize hδ (mul_le_mul_of_nonneg_right hM hz)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hM _) (Nat.cast_nonneg _))

theorem Estimate.neg (h : Estimate g d z δ L X) (hδ : 0 ≤ δ) (hz : 0 ≤ z)
    (hL : 0 ≤ L) : Estimate g d z δ L (-X) := by
  simpa using h.scale (-1) hδ hz hL

theorem Estimate.rev (h : Estimate g d z δ L (X-Y)) (hδ : 0 ≤ δ) (hz : 0 ≤ z)
    (hL : 0 ≤ L) : Estimate g d z δ L (Y-X) := by
  simpa using h.neg hδ hz hL

theorem Estimate.change_product {A B : Block ℂ n p}
    (h : Estimate g d z δ L (X-Y)) (h' : Estimate g d z δ M (A-B))
    (ha : ‖A‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    Estimate g d z δ (L+M) (X*A-Y*B) := by
  have he := (h.mul_right ha).add (h'.mul_left hy) hδ hL hM
  rwa [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel] at he

theorem uniform_sum {ι : Type*} (T : Finset ι) {A : ι → Block ℂ m n}
    (h : ∀ i ∈ T, Estimate g d z δ L (A i)) (hδ : 0 ≤ δ) (hL : 0 ≤ L) :
    Estimate g d z δ (T.card*L) (∑ i ∈ T, A i) := by
  induction T using Finset.induction_on with
  | empty => simpa using zero g d z δ m n
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h _ (Finset.mem_insert_of_mem hj)) hδ hL (by positivity)

end BoundaryDomains.Gauge
