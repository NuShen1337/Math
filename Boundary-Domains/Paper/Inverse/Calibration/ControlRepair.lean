import Paper.Inverse.Calibration.MainRepair
import Theoretical.Inverse.MatrixDimension.MatrixModel

/-! # Repair in physical order Nd, with normalized rank at every exposed label -/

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

variable [Fintype I] [Fintype J] [Fintype S] [Fintype L]
open scoped Matrix ComplexOrder

theorem matrix_repair (C : Layout I J S L) (hn : 4 ≤ Fintype.card I) (hd : 0 < d)
    {X : Control I J S L → Square (Fintype.card I*d)} (h : C.Valid X) :
    ∃ (D : Scale (Square (Fintype.card I*d))) (Z : Control I J S L → Square (Fintype.card I*d)), D.tr = matrixTr _ ∧
      C.Ideal D Z ∧ ∀ u,
        ((X (C.exposed u) - Z (C.exposed u)).rank:ℝ) / (Fintype.card I*d:ℕ) ≤
        C.cost * C.deficit D X := by
  have hm : 1 ≤ Fintype.card I := by omega
  obtain ⟨D,hD,hr⟩ := matrix_model (Nat.mul_pos hm hd)
  obtain ⟨P,hp,hu⟩ := matrix_axis hm hd
  rw [← hD] at hu
  obtain ⟨Z,hz,ht⟩ := h.repair hp hu
  refine ⟨D,Z,hD,hz,fun u => ?_⟩
  rw [← hr]
  exact ht u

end BoundaryDomains.Free
