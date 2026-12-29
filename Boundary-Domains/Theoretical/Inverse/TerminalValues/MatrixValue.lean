import Theoretical.Inverse.MatrixDimension.MatrixModel
import Statement.Inverse.TerminalValues.CopyNames
import Theoretical.Foundations.Tables.Optimality

/-! # The matrix maximum uses the physical, uncompressed trace -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L H : Type} {F G : I → R} {b : ℝ}
variable {f : Frame I J} {M N : J → R} {Y : J → Bool → R} {v : I → R}
variable [Fintype I] {C : Layout I J S L} {X : Control I J S L → R}

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

omit [Fintype I] in
theorem matrix_maximum [Fintype V] (E : V → V → Prop) (D : Scale (Square d))
    (hD : D.tr = matrixTr d) :
    IsGreatest (values D.tr E) (optimum .complex E d 0) := by
  have hs (T : Table V d) (ht : ∀ i, IsStarProjection (T i)) :
      ∑ i, D.tr (T i) = score T := by
    rw [score,totalRank,Nat.cast_sum,sum_div,hD]
    exact sum_congr rfl fun i _ => matrix_tr (ht i)
  constructor
  · obtain ⟨T,ht,he⟩ := optimum_attained .complex E d le_rfl
    have hp (i) := matrix_proj.mpr (ht.proj i)
    exact ⟨T,⟨hp,fun i j h => norm_le_zero_iff.mp (ht.edge i j h)⟩,(hs T hp).trans he⟩
  · rintro _ ⟨T,ht,rfl⟩
    have hv : Fits .complex E 0 T := ⟨fun i => matrix_proj.mp (ht.proj i),
      fun _ _ _ => trivial,fun i j h => by rw [ht.edge i j h,norm_zero]⟩
    exact (hs T ht.proj).le.trans hv.le_optimum

end BoundaryDomains.Free
