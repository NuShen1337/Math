import Theoretical.Inverse.MatrixDimension.MatrixComparison

/-! # The scale, rank and one-axis projection in order Nd -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

open Matrix
open scoped Matrix ComplexOrder

theorem matrix_model (hd : 0 < d) :
    ∃ D : Scale (Square d), D.tr = matrixTr d ∧
      ∀ X : Square d, D.rk X = (X.rank:ℝ)/d := by
  choose S hp he hk hr using fun X : Square d => matrix_support X
  have hs (X : Square d) : matrixTr d (S X) = (X.rank:ℝ)/d := by rw [matrix_tr (hp _),hr]
  have hb (X : Square d) : matrixTr d (S (star X)) = matrixTr d (S X) := by
    rw [hs,hs,Matrix.star_eq_conjTranspose,rank_conjTranspose]
  have hu : matrixTr d 1 = 1 := by
    rw [matrix_tr (.one _),rank_one,Fintype.card_fin,div_self (by positivity)]
  have hc (A B : Square d) : matrixTr d (A*B) = matrixTr d (B*A) := by
    change (A*B).trace.re/d = (B*A).trace.re/d
    rw [trace_mul_comm]
  exact ⟨⟨matrixTr d,hu,fun P h => by rw [matrix_tr h]; positivity,
    hc,matrix_faithful hd,S,hp,he,hk,hb,matrix_comparison hd⟩,rfl,hs⟩

theorem matrix_axis (hn : 1 ≤ n) (hd : 0 < d) :
    ∃ P : Square (n*d), IsStarProjection P ∧ (n:ℝ) * matrixTr _ P = 1 := by
  have h : d ≤ (1 : Square (n*d)).rank := by
    rw [rank_one,Fintype.card_fin]
    exact Nat.le_mul_of_pos_left d hn
  obtain ⟨P,hp,_,ht⟩ := Compiler.take_rank (matrix_proj.mp (.one _)) h
  refine ⟨P,matrix_proj.mpr hp,?_⟩
  rw [matrix_tr (matrix_proj.mpr hp),ht,Nat.cast_mul,← mul_div_assoc,div_self (by positivity)]

end BoundaryDomains.Free
