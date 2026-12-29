import Theoretical.Inverse.FactorNorm.ActionRing
import Theoretical.Inverse.FactorNorm.OperatorLimits

/-! # The intrinsic hypotheses give a unital C*-algebra -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem FiniteFactor.operator_complete (F : FiniteFactor τ) :
    letI := F.actionRing
    CompleteSpace R := by
  let inst := F.actionRing
  apply Metric.complete_of_cauchySeq_tendsto
  intro X h
  obtain ⟨r,hr,hb⟩ := cauchySeq_bdd h
  have hx (i : ℕ) : ‖X i‖ ≤ r + ‖X 0‖ := by
    have hi := hb i 0
    rw [dist_eq_norm] at hi
    have hd := norm_add_le (X i-X 0) (X 0)
    rw [sub_add_cancel] at hd
    exact hd.trans (add_le_add hi.le le_rfl)
  rw [Metric.cauchySeq_iff] at h
  simp only [dist_eq_norm] at h
  obtain ⟨A,ha⟩ := F.operator_limit (X := X) (add_pos_of_pos_of_nonneg hr (norm_nonneg _)) hx h
  exact ⟨A,tendsto_iff_norm_sub_tendsto_zero.mpr ha⟩

abbrev FiniteFactor.leftAlgebra (F : FiniteFactor τ) : CStarAlgebra R :=
  letI := F.actionRing
  { F.actionRing, (inferInstance : StarRing R), (inferInstance : Algebra ℂ R) with
    toCompleteSpace := F.operator_complete
    norm_mul_self_le := F.leftNorm_cstar
    norm_smul_le := F.leftNorm_scale
    star_smul := F.star_scale }

theorem FiniteFactor.norm_leftAlgebra (F : FiniteFactor τ) (X : R) :
    letI := F.leftAlgebra
    ‖X‖ = leftNorm τ X := by
  rfl

end BoundaryDomains.Tracial
