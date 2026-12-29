import Statement.Bounds.Flow.ThreeLines
import Paper.Bounds.Flow.GlobalPath
import Theoretical.Foundations.Corners.JoinTables
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # An initially orthogonal pair moves off its edge constraint -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

theorem moving_edge {V : Type} [Fintype V] {d : ℕ} {P : Table V d}
    {Q : ℝ → Table V d} (h : IsPath P Q) {u v : V}
    (hn : velocity P u * P v + P u * velocity P v ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Q t u * Q t v ≠ 0 := by
  have ht := h.2 0 le_rfl
  have hp := (hasDerivAt_pi.mp ht u).mul (hasDerivAt_pi.mp ht v)
  have hx : velocity (Q 0) u * Q 0 v + Q 0 u * velocity (Q 0) v ≠ 0 := by
    rw [h.1]
    exact hn
  exact (hp.eventually_ne hx).filter_mono (nhdsGT_le_nhdsNE _)

theorem loss_of_orthogonality :
    Fits .complex oneEdge.Adj 0 threeLines ∧ oneEdge.Adj 0 1 ∧
    (velocity threeLines 0 * threeLines 1 + threeLines 0 * velocity threeLines 1) 0 1 = -1/2 ∧
    ∃ Q : ℝ → Table (Fin 3) 2, IsPath threeLines Q ∧
      (∀ t ≥ 0, ∀ i, IsProjection (Q t i) ∧ (Q t i).rank = (threeLines i).rank) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Q t 0 * Q t 1 ≠ 0 ∧ ¬ Fits .complex oneEdge.Adj 0 (Q t) := by
  have hp (i : Fin 3) : IsProjection (threeLines i) := by
    constructor <;> ext u v <;> fin_cases i <;> fin_cases u <;> fin_cases v <;>
      norm_num [threeLines,Matrix.mul_apply,Fin.sum_univ_two]
  have h01 : oneEdge.Adj 0 1 := Or.inl ⟨rfl,rfl⟩
  have hq : threeLines 0 * threeLines 1 = 0 := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [threeLines,Matrix.mul_apply,Fin.sum_univ_two]
  have he : Fits .complex oneEdge.Adj 0 threeLines := by
    refine ⟨hp,fun _ _ _ => by simp [Coeff.admits],?_⟩
    rintro u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [hq,norm_zero]
    · rw [norm_reverse (hp _) (hp _),hq,norm_zero]
  have hv : (velocity threeLines 0 * threeLines 1 +
      threeLines 0 * velocity threeLines 1) 0 1 = -1/2 := by
    norm_num [velocity,mass,Fin.sum_univ_succ,Matrix.mul_apply,threeLines,Complex.real_smul]
  obtain ⟨Q,hQ,hr⟩ := global_path hp
  refine ⟨he,h01,hv,Q,hQ,hr,?_⟩
  have hn : velocity threeLines 0 * threeLines 1 + threeLines 0 * velocity threeLines 1 ≠ 0 := by
    intro hu
    rw [hu] at hv
    norm_num at hv
  filter_upwards [moving_edge hQ hn] with t ht
  exact ⟨ht,fun hf => ht (norm_le_zero_iff.mp (hf.edge 0 1 h01))⟩

end BoundaryDomains.Bounds.Flow
