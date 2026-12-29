import Theoretical.Inverse.TraceNormalization.IntegerUnitary
import Theoretical.Inverse.TraceNormalization.UniformEstimates
import Theoretical.Inverse.Transfer.RankLiftUnit
import Theoretical.Inverse.Transfer.Semantics

/-! # Every image element has a uniformly bounded matrix representative -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower} {A B : D.Rows}

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {φ : R →+* D.Space}

theorem bounded_representative (F : Tracial.FiniteFactor τ) (hφ : PreservesStar φ) (x : R) :
    ∃ C : D.Rows, D.reduce C = φ x ∧ D.controlled C := by
  let inst := F.leftAlgebra
  let ord := F.actionOrder
  let so := F.actionStarOrdered
  obtain ⟨q,u,v,hu,hv,hx⟩ := rational_unitaries x
  obtain ⟨U,hU,hu'⟩ := unit_lift (unitary_map φ hφ hu)
  obtain ⟨V,hV,hv'⟩ := unit_lift (unitary_map φ hφ hv)
  have h₁ := Tower.controlled.of_unitary hu'
  have h₂ := Tower.controlled.of_unitary hv'
  refine ⟨algebraMap ℂ D.Rows (q:ℂ) * (U + star U + V - star V),?_,
    (Tower.controlled.scalar D q).mul (((h₁.add h₁.adj).add h₂).sub h₂.adj)⟩
  have hq : D.reduce (algebraMap ℂ D.Rows (q:ℂ)) = φ (algebraMap ℂ R (q:ℂ)) :=
    rational_value (D.reduce.comp (algebraMap ℂ D.Rows)) (φ.comp (algebraMap ℂ R)) q
  rw [hx,map_mul,map_mul,hq,map_sub,map_sub,map_add,map_add,map_add,map_add,
    ← reduce_star,← reduce_star,hU,hV,hφ,hφ]

end BoundaryDomains.RankRing
