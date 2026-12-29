import Statement.Inverse.Shared.SharedData
import Theoretical.Inverse.Rounding.EffectTrace
import Theoretical.Foundations.GroupActions.MetricStep
import Mathlib.Tactic.Module

/-! # Unitaries, contractions and the trace of a one-sided error -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open Forms Rounding

theorem defect_effect (h : A ∈ unitary (Square d)) : Effect (defect A) := by
  have h₁ : Aᴴ * A = 1 := h.1
  have h₂ : defect A = (1/4:ℂ) • ((1-A)ᴴ * (1-A)) := by
    rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,h₁,defect]
    module
  have h₃ : 1 - defect A = (1/4:ℂ) • ((1+A)ᴴ * (1+A)) := by
    rw [conjTranspose_add,conjTranspose_one,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_one,h₁,defect]
    module
  exact ⟨h₂.symm ▸ (posSemidef_conjTranspose_mul_self _).smul
    (by simp : (0:ℂ) ≤ 1/4),h₃.symm ▸ (posSemidef_conjTranspose_mul_self _).smul
    (by simp : (0:ℂ) ≤ 1/4)⟩

theorem resolved_bound (U : Frame d) (z : Fin d → ℝ) {b : ℝ}
    (h : ∀ k, z k ≤ b) :
    ((b:ℂ) • (1 : Square d) - resolve U z).PosSemidef := by
  rw [← resolve_const U,resolve_sub]
  exact (posSemidef_diagonal_iff.mpr (fun i =>
    (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr (h i)))).mul_mul_conjTranspose_same _

theorem one_sided_trace (ha : A.IsHermitian) {b : ℝ}
    (hb : ((b:ℂ) • (1 : Square d) - A).PosSemidef) :
    A.trace.re ≤ b * A.rank := by
  let U : Frame d := ha.eigenvectorUnitary
  let a := ha.eigenvalues
  have he : A = resolve U a := ha.spectral_theorem
  have hc := hb.conjTranspose_mul_mul_same (U : Square d)
  rw [he,resolve,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,frame_cancel,← Matrix.mul_assoc,← Matrix.mul_assoc,
    frame_cancel,Matrix.one_mul,Matrix.mul_assoc,frame_cancel,Matrix.mul_one] at hc
  rw [he,resolve_trace,resolve_rank,← sum_boole,mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · have hi := (Complex.nonneg_iff.mp (hc.diag_nonneg (i := i))).1
    simpa using hi
  · next hn => simp [not_ne_iff.mp hn]

end BoundaryDomains.Program
