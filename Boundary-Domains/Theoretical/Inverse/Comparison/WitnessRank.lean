import Statement.Inverse.Comparison.SupportCutData
import Theoretical.Inverse.RankIdeal.RankLaws
import Theoretical.Inverse.RankIdeal.StarBlocks

/-! # Comparison witnesses survive a unital star-ring homomorphism -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [Ring R] [StarRing R] {D : Tower} {φ : R →+* D.Space}

theorem map_adjoint (hφ : PreservesStar φ) (X : Matrix I J R) :
    Xᴴ.map φ = (X.map φ)ᴴ := by
  exact Matrix.ext fun i j => hφ (X j i)

theorem rank_of_witness [Fintype I] [Fintype J] (hφ : PreservesStar φ)
    {P : Matrix I I R} {Q : Matrix J J R} {U : Matrix J I R}
    (hp : Uᴴ*U = P) (hq : Q*U = U) :
    D.rk (P.map φ) ≤ D.rk (Q.map φ) := by
  rw [← hp,Matrix.map_mul,map_adjoint hφ,rk_gram]
  have he := congrArg (fun X : Matrix J I R => X.map φ) hq
  change (Q*U).map φ = U.map φ at he
  rw [Matrix.map_mul] at he
  exact (congrArg D.rk he.symm).trans_le (rk_mul_left _ _)

theorem rank_mono [Fintype I] [Fintype J] {τ : R → ℂ} (hc : Comparable τ)
    (hφ : PreservesStar φ) {P : Matrix I I R} {Q : Matrix J J R}
    (hp : Proj P) (hq : Proj Q) (he : mtrace τ P ≤ mtrace τ Q) :
    D.rk (P.map φ) ≤ D.rk (Q.map φ) := by
  obtain ⟨U,ha,hb⟩ := hc I J P Q hp hq he
  exact rank_of_witness hφ ha hb

end BoundaryDomains.RankRing
