import Theoretical.Inverse.Comparison.CompareTrace

/-! # Multiplication on either side bounds the rank of an image -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [Ring R] [StarRing R] [Algebra ℂ R] [Fintype I] [Fintype J] {τ : R → ℂ}
  {D : Tower} {φ : R →+* D.Space} {X : Matrix I J R} {P : Matrix J J R}

theorem rank_upper (ht : Tracial.FiniteFactor τ) (hc : Comparable τ)
    (hφ : PreservesStar φ) (hp : Supports X P) :
    D.rk (X.map φ) ≤ mtrace τ P := by
  have hv := rk_mul_right (X.map φ) (P.map φ)
  rwa [← Matrix.map_mul,hp.2.1,trace_preserved ht hc hφ hp.1] at hv

theorem rank_lower (ht : Tracial.FiniteFactor τ) (hc : Comparable τ)
    (hφ : PreservesStar φ) (Y : Matrix J I R) (hy : Proj (Y*X)) :
    mtrace τ (Y*X) ≤ D.rk (X.map φ) := by
  rw [← trace_preserved ht hc hφ hy,Matrix.map_mul]
  exact rk_mul_right _ _

theorem rank_from_cuts (ht : Tracial.FiniteFactor τ) (hc : Comparable τ)
    (hs : SupportCuts τ) (hφ : PreservesStar φ) (X : Matrix I J R) :
    ∃ P : Matrix J J R, Supports X P ∧ D.rk (X.map φ) = mtrace τ P := by
  obtain ⟨P,hp,hc'⟩ := hs I J X
  refine ⟨P,hp,le_antisymm (rank_upper ht hc hφ hp) ?_⟩
  by_contra! he
  obtain ⟨Y,hy,h⟩ := hc' _ (sub_pos.mpr he)
  linarith [rank_lower ht hc hφ Y hy]

end BoundaryDomains.RankRing
