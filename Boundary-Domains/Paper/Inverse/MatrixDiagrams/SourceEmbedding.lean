import Paper.Inverse.Transfer.UniversalStatements
import Paper.Inverse.FiniteTrace.SourceFactor

/-! # Representatives of any trace subalgebra of the fixed source -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

open Tracial

theorem negligible_difference {w : Ultrafilter ℕ} {A B : SeqMat}
    (h : quotient w A = quotient w B) :
    negligible w (D:=id) (fun n => A.val n - B.val n) := by
  exact (quotient_eq (ω:=(w:Filter ℕ)) A B).mp h

theorem source_embedding [Ring R] [StarRing R] [Algebra ℂ R] {w : Ultrafilter ℕ}
    (hw : (w:Filter ℕ) ≤ atTop) (φ : R →ₐ[ℂ] Product w) (hi : Function.Injective φ)
    (hs : ∀ X, φ (star X) = star (φ X)) :
    Nonempty (MatrixEmbedding (fun X => tau w (φ X))) := by
  choose A ha using fun X => quotient_onto (w:Filter ℕ) (φ X)
  refine ⟨⟨ℕ,w,id,(eventually_gt_atTop 0).filter_mono hw,fun X => (A X).val,
    fun X => bounded_norm (A X),?_,?_,?_,?_,?_,?_⟩⟩
  · intro z
    have h : quotient w (A (algebraMap ℂ R z)) = quotient w (z • (1:SeqMat)) := by
      rw [ha,φ.commutes,map_smul,map_one,Algebra.algebraMap_eq_smul_one]
    have hv := negligible_difference (w:=w) h
    exact hv
  · intro X Y
    have h : quotient w (A (X+Y)) = quotient w (A X + A Y) := by rw [ha,map_add,map_add,ha,ha]
    have hv := negligible_difference (w:=w) h
    exact hv
  · intro X Y
    have h : quotient w (A (X*Y)) = quotient w (A X * A Y) := by rw [ha,map_mul,map_mul,ha,ha]
    have hv := negligible_difference (w:=w) h
    exact hv
  · intro X
    have h : quotient w (A (star X)) = quotient w (star (A X)) := by
      rw [ha,hs,← quotient_star,ha]
    have hv := negligible_difference (w:=w) h
    exact hv
  · intro X hx
    apply hi
    rw [map_zero,← ha]
    exact (quotient_zero (ω:=(w:Filter ℕ)) (A X)).mpr hx
  · intro X
    rw [← ha X]
    exact tau_limit w (A X)

end BoundaryDomains.RankRing
