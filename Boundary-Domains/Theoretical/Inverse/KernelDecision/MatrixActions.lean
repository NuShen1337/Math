import Statement.Inverse.KernelDecision.Packets
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Passing between matrices and complex linear isometries -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

theorem compose_vec (A B : Square d) (x : Vec d) :
    toEuclideanLin A (toEuclideanLin B x) = toEuclideanLin (A*B) x := by
  apply PiLp.ext
  intro i
  exact congrFun (mulVec_mulVec x.ofLp A B) i

theorem identity_vec (x : Vec d) : toEuclideanLin (1 : Square d) x = x := by
  apply PiLp.ext
  intro i
  exact congrFun (one_mulVec x.ofLp) i

theorem realize_unitary (U : Vec d ≃ₗᵢ[ℂ] Vec d) :
    ∃ A ∈ unitary (Square d), ∀ x, toEuclideanLin A x = U x := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  refine ⟨_,U.toMatrix_mem_unitaryGroup b b,?_⟩
  intro x
  rw [toEuclideanLin_eq_toLin_orthonormal,Matrix.toLin_toMatrix]
  rfl

theorem realize_operator {A : Square d} (h : A ∈ unitary (Square d)) :
    ∃ U : Vec d ≃ₗᵢ[ℂ] Vec d, ∀ x, toEuclideanLin A x = U x := by
  have he (x y : Vec d) : inner ℂ (toEuclideanLin A x) (toEuclideanLin A y) = inner ℂ x y := by
    rw [← LinearMap.adjoint_inner_left,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      compose_vec,show Aᴴ*A = 1 from h.1,identity_vec]
  let f := (toEuclideanLin A).isometryOfInner he
  have hf : Function.Surjective f := by
    intro x
    refine ⟨toEuclideanLin Aᴴ x,?_⟩
    change toEuclideanLin A _ = _
    rw [compose_vec,show A*Aᴴ = 1 from h.2,identity_vec]
  exact ⟨LinearIsometryEquiv.ofSurjective f hf,fun _ => rfl⟩

theorem action_word {X : Table V d} {U : Operators V (Vec d)}
    (hx : ∀ v, X v ∈ unitary (Square d)) (he : ∀ v x, toEuclideanLin (X v) x = U v x)
    (x : Vec d) (w : Wrd V) :
    toEuclideanLin (wordValue X w) x = applyWord U x w := by
  induction w with
  | nil => exact identity_vec x
  | cons a w ih =>
    rw [wordValue,applyWord,← compose_vec,ih]
    rcases a with ⟨u,b⟩
    cases b
    · exact he u _
    · apply (U u).injective
      change U u (toEuclideanLin (X u)ᴴ _) = U u ((U u).symm _)
      rw [LinearIsometryEquiv.apply_symm_apply,← he,compose_vec,
        show X u*(X u)ᴴ = 1 from (hx u).2,identity_vec]

end BoundaryDomains.KernelDecision
