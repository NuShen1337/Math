import Theoretical.Bounds.StabilityFlow.TraceEstimate
import Theoretical.Bounds.StabilityFlow.TrajectoryDistance

/-! # The change of the normalized second moment is independent of order -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

variable {S : Table V d} {U : ℝ → Table V d}

theorem value_change {A B : Table V d} (hp : ∀ i, IsProjection (A i))
    (hs : ∀ i, IsProjection (B i)) (hr : 0 < totalRank P)
    (he : totalRank S = totalRank P) (ha : totalRank A = totalRank P)
    (hb : totalRank B = totalRank S) :
    value P A - value S B ≤ 2 * Fintype.card V * ‖A-B‖ := by
  have h := (trace_distance hp hs).trans (mul_le_mul_of_nonneg_left
    (mass_change A B) (by positivity))
  rw [ha,hb,he] at h
  rw [value,value,he,← sub_div,div_le_iff₀ (by positivity)]
  exact h.trans (le_of_eq (by ring))

theorem reading_distance (hq : IsPath P Q) (hu : IsPath S U)
    (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) (hs : ∀ t ≥ 0, ∀ i, IsProjection (U t i))
    (hr : 0 < totalRank P) (he : totalRank S = totalRank P)
    (ha : totalRank (Q T) = totalRank P) (hb : totalRank (U T) = totalRank S)
    (ht : 0 ≤ T) :
    |value P (Q T) - value S (U T)| ≤
      2 * Fintype.card V * (‖P-S‖ * Real.exp (5 * Fintype.card V * T)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (trajectory_distance hq hu hp hs ht)
    (by positivity))
  rw [abs_le,neg_le]
  rw [neg_sub]
  constructor
  · rw [norm_sub_rev]
    exact value_change (hs T ht) (hp T ht) (he.symm ▸ hr) he.symm hb ha
  exact value_change (hp T ht) (hs T ht) hr he ha hb

end BoundaryDomains.Bounds.Flow
