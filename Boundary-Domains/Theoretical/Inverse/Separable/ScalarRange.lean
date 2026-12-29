import Statement.Inverse.Separable.NearData
import Theoretical.Inverse.TraceMetric.ProbeBounds

/-! # A countable set of scalars dense for the trace length -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem scalar_distance (F : FiniteFactor τ) (z a : ℂ) :
    lengthTwo τ (algebraMap ℂ R z - algebraMap ℂ R a) = dist z a := by
  rw [← map_sub,Algebra.algebraMap_eq_smul_one,F.length_scale,dist_eq_norm]
  have h : τ 1 = 1 := by simpa using F.normalized 1
  simp [lengthTwo,squareTwo,h]

theorem scalar_seed (F : FiniteFactor τ) :
    ∃ A : Set R, A.Countable ∧ ∀ B, A ⊆ B → ScalarDense τ B := by
  obtain ⟨L,hl,hd⟩ := TopologicalSpace.exists_countable_dense ℂ
  refine ⟨algebraMap ℂ R '' L,hl.image _,fun B hb z ε hε => ?_⟩
  obtain ⟨a,ha,hm⟩ := Metric.dense_iff.mp hd z ε hε
  exact ⟨_,hb ⟨a,hm,rfl⟩,by rw [scalar_distance F,dist_comm]; exact ha⟩

end BoundaryDomains.Tracial
