import Theoretical.Inverse.RankScalars.ProductRoots

/-! # The imaginary unit orients every algebraic scalar at once -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d m : ℕ} {D : Tower} {A B X Y : D.Space} {c e : ℂ →+* D.Space}
variable {x y : ℝ} {z : ℂ}

theorem algebraic_parts (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (z.re:ℂ) ∧ IsAlgebraic ℚ (z.im:ℂ) := by
  have hbar : IsAlgebraic ℚ (star z) :=
    IsAlgebraic.algHom ((Complex.conjAe.restrictScalars ℚ).toAlgHom) hz
  have hi : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  have hh : IsAlgebraic ℚ ((1:ℂ)/2) := by
    simpa using (isAlgebraic_algebraMap (A := ℂ) ((1:ℚ)/2))
  have hr : (z.re:ℂ) = (z + star z)*(1/2) := by
    apply Complex.ext <;> simp
    ring
  have hm : (z.im:ℂ) = (star z - z)*Complex.I*(1/2) := by
    apply Complex.ext <;> simp
    ring
  rw [hr,hm]
  exact ⟨(hz.add hbar).mul hh,((hbar.sub hz).mul hi).mul hh⟩

theorem algebraic_fixed (hc : PreservesStar c)
    (hi : c Complex.I = algebraMap ℂ D.Space Complex.I)
    (hz : IsAlgebraic ℚ z) : c z = algebraMap ℂ D.Space z := by
  obtain ⟨hr,hm⟩ := algebraic_parts hz
  rw [← Complex.re_add_im z,map_add,map_add,map_mul,map_mul,real_algebraic_fixed hc hr,
    real_algebraic_fixed hc hm,hi]

end BoundaryDomains.RankRing
