import Statement.Inverse.SpectralCuts.ContinuousCuts
import Theoretical.Inverse.TraceConvergence.TraceProducts

/-! # Monotonicity and the trace cost of an increase between contractions -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B : R} {m n : ℕ}

theorem FiniteFactor.trace_nonneg (F : FiniteFactor τ) (ha : 0 ≤ A) :
    0 ≤ (τ A).re := by
  have h := F.nonneg (CFC.sqrt A)
  rwa [squareTwo,(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq,
    CFC.sqrt_mul_sqrt_self A ha] at h

theorem FiniteFactor.trace_mono (F : FiniteFactor τ) (h : A ≤ B) : (τ A).re ≤ (τ B).re := by
  have hn := F.trace_nonneg (sub_nonneg.mpr h)
  rwa [F.trace_sub,Complex.sub_re,sub_nonneg] at hn

theorem FiniteFactor.trace_upper (F : FiniteFactor τ) (h : A ≤ 1) :
    (τ A).re ≤ 1 := by
  have ho := F.normalized 1
  rw [map_one] at ho
  simpa only [ho,Complex.one_re] using F.trace_mono h

theorem FiniteFactor.square_le_trace (F : FiniteFactor τ) (ha : 0 ≤ A) (hb : A ≤ 1) :
    squareTwo τ A ≤ (τ A).re := by
  rw [squareTwo,(IsSelfAdjoint.of_nonneg ha).star_eq]
  apply F.trace_mono
  simpa only [pow_one,sq] using CStarAlgebra.pow_antitone hb ha (show 1 ≤ (2:ℕ) by decide)

end BoundaryDomains.Tracial
