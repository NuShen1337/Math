import Theoretical.Inverse.RankScalars.ScalarOrder

/-! # A real image admits no eigenvector with a nonreal scalar -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d m : ℕ} {D : Tower} {A B X Y : D.Space} {c e : ℂ →+* D.Space}
variable {x y : ℝ} {z : ℂ}

theorem nonreal_kernel (hx : star X = X) (hz : star z ≠ z)
    (h : X*Y = algebraMap ℂ D.Space z * Y) : Y = 0 := by
  have hs := congrArg star h
  rw [star_mul,star_mul,hx,Moment.star_scalar] at hs
  apply gram_eq_zero
  apply scalar_kernel (algebraMap ℂ D.Space) (sub_ne_zero.mpr hz)
  rw [map_sub,sub_mul,← mul_assoc,Algebra.commutes (star z) (star Y),← hs,
    mul_assoc,h,← mul_assoc,← mul_assoc,Algebra.commutes z (star Y),sub_self]

theorem scalar_eigenvalue (hc : PreservesStar c) (hz : z ≠ (x:ℂ))
    (h : (c (x:ℂ) - algebraMap ℂ D.Space z) * Y = 0) : Y = 0 := by
  rw [sub_mul,sub_eq_zero] at h
  by_cases he : star z = z
  · obtain ⟨y,rfl⟩ := Complex.conj_eq_iff_real.mp he
    exact distinct_kernel hc (fun z => (Moment.star_scalar D z).symm)
      (fun hxy => hz (by rw [hxy])) h
  · exact nonreal_kernel (real_star hc x) he h

end BoundaryDomains.RankRing
