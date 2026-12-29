import Theoretical.Inverse.Comparison.CopyTrace
import Theoretical.Inverse.Comparison.WitnessRank
import Theoretical.Inverse.Comparison.OrderApprox
import Theoretical.Inverse.Comparison.TraceFactor

/-! # Finitely many diagonal copies squeeze the rank of every image projection -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [Ring R] [StarRing R] [Algebra ℂ R] [Fintype I] {τ : R → ℂ}
  {D : Tower} {φ : R →+* D.Space}

theorem trace_preserved (ht : Tracial.FiniteFactor τ) (hc : Comparable τ)
    (hφ : PreservesStar φ) {P : Matrix I I R} (hp : Proj P) :
    D.rk (P.map φ) = mtrace τ P := by
  apply multiple_squeeze (projection_trace_nonneg ht hp) (rk_nonnegative _)
  · intro m n h
    have he : mtrace τ (copies m P) ≤ mtrace τ (1 : Matrix (Fin n) (Fin n) R) := by
      rw [mtrace_copies,mtrace_one ht,Fintype.card_fin]
      exact h
    have ho := rank_mono hc hφ (proj_copies hp m) (proj_one R (Fin n)) he
    rwa [rk_map_copies,rk_map_one,Fintype.card_fin] at ho
  · intro m n h
    have he : mtrace τ (1 : Matrix (Fin n) (Fin n) R) ≤ mtrace τ (copies m P) := by
      rw [mtrace_copies,mtrace_one ht,Fintype.card_fin]
      exact h
    have ho := rank_mono hc hφ (proj_one R (Fin n)) (proj_copies hp m) he
    rwa [rk_map_copies,rk_map_one,Fintype.card_fin] at ho

end BoundaryDomains.RankRing
