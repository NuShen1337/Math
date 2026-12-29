import Statement.Inverse.Compiler.GaugeData
import Theoretical.Bounds.Compression.Energy
import Mathlib.Analysis.Matrix.Normed

/-! # The Frobenius estimate for a rectangular reader -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Finset Bounds
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Classical

variable {d m n p q : ℕ} {z δ L M : ℝ} {g : Kind} {X Y : Block ℂ m n}

theorem hs_norm (X : Block ℂ m n) : ‖X‖ = Real.sqrt (energy X) := by
  rw [Matrix.frobenius_norm_def,energy_entries,Real.sqrt_eq_rpow,sum_comm]
  simp only [Real.rpow_two]

theorem hs_sum (X Y : Block ℂ m n) :
    Real.sqrt (energy (X+Y)) ≤ Real.sqrt (energy X) + Real.sqrt (energy Y) := by
  simpa only [hs_norm] using norm_add_le X Y

theorem hs_adjoint (X : Block ℂ m n) : energy Xᴴ = energy X := by
  rw [energy,pair,conjTranspose_conjTranspose,trace_mul_comm]
  rfl

theorem hs_scalar (X : Block ℂ m n) (c : ℂ) : energy (c • X) = ‖c‖^2 * energy X := by
  rw [energy_entries,energy_entries]
  simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,mul_sum]

theorem hs_add_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : energy X ≤ a^2*c) (hy : energy Y ≤ b^2*c) :
    energy (X+Y) ≤ (a+b)^2*c := by
  have h := (hs_sum X Y).trans (add_le_add (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha,
    Real.sqrt_sq hb,← add_mul] at h
  have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt (energy_nonneg _),mul_pow,Real.sq_sqrt hc] at ht

end BoundaryDomains.Gauge
