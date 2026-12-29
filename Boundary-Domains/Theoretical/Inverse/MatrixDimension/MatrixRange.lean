import Statement.Inverse.Dimension.MatrixDimensionData
import Theoretical.Foundations.Coefficients.ColumnSupport
import Theoretical.Inverse.Dimension.CornerRules

/-! # Right supports in the matrix model -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

open Matrix
open scoped Matrix ComplexOrder

theorem matrix_proj {A : Square d} : IsStarProjection A ↔ IsProjection A :=
  ⟨fun h => ⟨sa h,sq h⟩,fun h => ⟨h.idem,h.hermitian⟩⟩

theorem matrix_support (X : Square d) :
    ∃ P : Square d, IsStarProjection P ∧ X*P=X ∧ (∀ Y, X*Y=0 → P*Y=0) ∧ P.rank=X.rank := by
  obtain ⟨P,L,hp,_,_,ha,hb,hc⟩ := Factor.range_matrix (A:=Xᴴ) (F:=.complex) (fun _ _ => trivial)
  have ht := congrArg Matrix.conjTranspose ha
  have hu := congrArg Matrix.conjTranspose hb
  rw [conjTranspose_mul,conjTranspose_conjTranspose,hp.hermitian] at ht hu
  rw [rank_conjTranspose] at hc
  exact ⟨P,matrix_proj.mpr hp,ht,fun Y h => by rw [← hu,Matrix.mul_assoc,h,mul_zero],hc⟩

theorem matrix_tr {P : Square d} (hp : IsStarProjection P) :
    matrixTr d P = (P.rank:ℝ)/d := by
  change P.trace.re / d = _
  rw [(matrix_proj.mp hp).trace_eq_rank,Complex.natCast_re]

theorem matrix_faithful (hd : 0 < d) (A : Square d)
    (h : matrixTr d (star A * A)=0) : A=0 := by
  change (Aᴴ*A).trace.re / d = 0 at h
  have hc : (Aᴴ*A).trace.re=0 := (div_eq_zero_iff.mp h).resolve_right (by positivity)
  have he : star (Aᴴ*A).trace = (Aᴴ*A).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext hc
  have hi := congrArg Complex.im he
  simp only [Complex.star_def,Complex.conj_im] at hi
  rw [Complex.zero_im]
  linarith

end BoundaryDomains.Free
