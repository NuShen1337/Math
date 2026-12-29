import Theoretical.Inverse.RankScalars.ScalarEigenvalue
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Annihilation by a split polynomial forces annihilation by the selected root -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d m : ℕ} {D : Tower} {A B X Y : D.Space} {c e : ℂ →+* D.Space}
variable {x y : ℝ} {z : ℂ}

theorem reduced_square (hx : star X = X) (h : X * (X*Y) = 0) : X*Y = 0 := by
  apply gram_eq_zero
  rw [star_mul,hx,mul_assoc,h,mul_zero]

theorem annihilated_by_roots (hc : PreservesStar c) (x : ℝ) (m : Multiset ℂ)
    (h : Polynomial.aeval (c (x:ℂ)) (m.map (fun z => Polynomial.X - Polynomial.C z)).prod * Y = 0) :
    (c (x:ℂ) - algebraMap ℂ D.Space (x:ℂ)) * Y = 0 := by
  induction m using Multiset.induction_on generalizing Y with
  | empty =>
    have hy : Y = 0 := by simpa using h
    rw [hy,mul_zero]
  | @cons z m ih =>
    rw [Multiset.map_cons,Multiset.prod_cons] at h
    by_cases hz : z = (x:ℂ)
    · rw [mul_comm,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,hz,mul_assoc] at h
      exact reduced_square (by rw [star_sub,real_star hc,Moment.star_scalar,
        Complex.star_def,Complex.conj_ofReal]) (ih h)
    · rw [map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,mul_assoc] at h
      exact ih (scalar_eigenvalue hc hz h)

theorem real_algebraic_fixed (hc : PreservesStar c) (hx : IsAlgebraic ℚ (x:ℂ)) :
    c (x:ℂ) = algebraMap ℂ D.Space (x:ℂ) := by
  let c' : ℂ →ₐ[ℚ] D.Space :=
    { c with
      commutes' := fun q => DFunLike.congr_fun
        (show c.comp (algebraMap ℚ ℂ) = algebraMap ℚ D.Space from Subsingleton.elim _ _) q }
  let p := (minpoly ℚ (x:ℂ)).map (algebraMap ℚ ℂ)
  have hp : Polynomial.aeval (c (x:ℂ)) p = 0 := by
    change Polynomial.aeval (c' (x:ℂ)) ((minpoly ℚ (x:ℂ)).map (algebraMap ℚ ℂ)) = 0
    rw [Polynomial.aeval_map_algebraMap,Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic
    ((minpoly.monic hx.isIntegral).map (algebraMap ℚ ℂ))] at hp
  have hr := annihilated_by_roots (Y := 1) hc x p.roots (by rw [hp,mul_one])
  rwa [mul_one,sub_eq_zero] at hr

end BoundaryDomains.RankRing
