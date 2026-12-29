import Theoretical.Inverse.TraceGate.SlotCount
import Theoretical.Inverse.RectangularPins.LowerProjection

/-! # Trace and adjoint formulas for the two slot projections -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Ring R] [StarRing R]

theorem projection_zone (R : Type) [Ring R] [StarRing R] (k l : ℕ) :
    Proj (zone R k l) := by
  constructor
  · ext i j
    by_cases h : i=j
    · subst j
      simp [zone,apply_ite star]
    · simp [zone,h,Ne.symm h]
  · rw [zone,diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

theorem projection_repeat {P : R} (ha : star P=P) (hi : P*P=P) (k : ℕ) :
    Proj (repeatSlot k P) := by
  constructor
  · ext i j
    by_cases h : i=j
    · subst j
      simp [repeatSlot,ha]
    · simp [repeatSlot,h,Ne.symm h]
  · rw [repeatSlot,diagonal_mul_diagonal,hi]

variable [Algebra ℂ R] {τ : R → ℂ}

theorem mtrace_zone (F : FiniteFactor τ) (hl : l ≤ k) : mtrace τ (zone R k l) = l := by
  have h0 := F.normalized 0
  have h1 := F.normalized 1
  rw [map_zero] at h0
  rw [map_one] at h1
  simp only [mtrace,zone,diagonal_apply_eq,apply_ite τ,apply_ite Complex.re,h0,h1,
    Complex.one_re,Complex.zero_re,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← Fintype.card_subtype,slot_count hl]

omit [StarRing R] [Algebra ℂ R] in
theorem mtrace_repeat (τ : R → ℂ) (P : R) (k : ℕ) :
    mtrace τ (repeatSlot k P) = (k:ℝ)*(τ P).re := by
  simp [mtrace,repeatSlot]

end BoundaryDomains.RankRing
