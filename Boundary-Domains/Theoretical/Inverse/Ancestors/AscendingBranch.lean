import Theoretical.Inverse.Ancestors.DyadicMeet
import Theoretical.Inverse.Ancestors.TwoAncestors

/-! # The two ancestries bracket the same spectral position -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem upper_branch (a : ℕ → ℝ) (ha : ∀ i < d, a i ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i < d, a (i/2) ≤ L.slow (a i) + t)
    (ht : 0 ≤ t) {i : ℕ} (hi : i < d) (j : ℕ) :
    a (i/2^j) ≤ L.levelAt j + (j:ℝ)*t := by
  induction j with
  | zero => simpa [L.level_zero] using (ha i hi).2
  | succ j ih =>
    have hj := (Nat.div_le_self i (2^j)).trans_lt hi
    have hh := L.upper_prop (ha _ hj) (L.level_closed j) (by positivity) ih
    rw [← next_parent,L.level_next,Nat.cast_succ]
    linarith only [hh,h _ hj]

theorem lower_branch (a : ℕ → ℝ) (ha : ∀ i < d, a i ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i < d, L.fast (a i) ≤ a (i/2) + t)
    (ht : 0 ≤ t) {i : ℕ} (hi : i < d) (h₀ : 1 ≤ a i+t) (j : ℕ) :
    L.fast^[j] 1 - (j+1:ℝ)*t ≤ a (i/2^j) := by
  induction j with
  | zero => simp; linarith
  | succ j ih =>
    have hj := (Nat.div_le_self i (2^j)).trans_lt hi
    have hh := L.lower_prop (L.fast_iterate j) (ha _ hj) (by positivity) ih
    rw [← next_parent,Function.iterate_succ_apply',Nat.cast_succ]
    linarith only [hh,h _ hj]

end BoundaryDomains.Clock.Curve
