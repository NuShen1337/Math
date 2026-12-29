import Paper.Bounds.MetricEndpoints.FlowAverage
import Paper.Bounds.FiniteReadings.OneRead

/-! # Stationary coincident lines with an unused coordinate -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

theorem repeated_line :
    ∃ P : Table Bool 2, Fits .complex (⊥ : SimpleGraph Bool).Adj 0 P ∧ P true = P false ∧
      (∀ i, (P i).rank = 1) ∧ score P = 1 ∧ IsPath P (fun _ => P) ∧ value P P = 2 := by
  let R := extend 1 (1:Square 1)
  let P : Table Bool 2 := fun _ => R
  have h : IsProjection (1:Square 1) := ⟨conjTranspose_one,Matrix.one_mul _⟩
  obtain ⟨hp,hr⟩ := extend_projection 1 h
  have ho : ∀ i, IsProjection (P i) := fun _ => hp
  have hi : ∀ i, (P i).rank = 1 := fun _ => hr.trans (by simp)
  have hd : totalRank P = 2 := by simp [totalRank,hi]
  have hm : ∀ i, mass P*P i = (2:ℝ) • P i := by
    intro i
    have hj : R*R = R := hp.idem
    simp [mass,P,Matrix.add_mul,hj,two_smul]
  have hv := Budget.balanced_velocity ho hm
  refine ⟨P,⟨ho,fun _ _ _ => ?_,fun _ _ h => h.elim⟩,rfl,hi,?_,
    ⟨rfl,fun t _ => ?_⟩,Budget.balanced_value ho (by omega) hm⟩
  · simp [Coeff.admits]
  · norm_num [score,hd]
  · rw [hv]
    exact hasDerivAt_const _ _

end BoundaryDomains.Bounds.Flow
