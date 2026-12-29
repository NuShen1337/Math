import Theoretical.Bounds.PrimitivePrice.GaussContent

/-! # Global product of non-archimedean factors for a primitive polynomial -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
open Polynomial
variable {p : ℤ[X]} {ι : Type}

theorem finite_max_support (x : K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => max (v x) 1) := by
  by_cases h : x = 0
  · simp [h]
    fun_prop
  · exact (FinitePlace.hasFiniteMulSupport h).max (by fun_prop)

theorem denominator_product [Fintype ι] {c : ℕ} {x : ι → K}
    (hc : 0 < c) (hp : p.IsPrimitive)
    (he : p.map (Int.castRingHom K) = C (c:K) * ∏ i, (X - C (x i))) :
    (∏ i, ∏ᶠ v : FinitePlace K, max (v (x i)) 1) = (c:ℝ)^finrank ℚ K := by
  rw [← finprod_prod_comm univ (fun v : FinitePlace K => fun i => max (v (x i)) 1)
    (fun i _ => finite_max_support (x i))]
  simp only [local_contribution _ hp he]
  have hz : (c:K) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [finprod_inv_distrib, FinitePlace.prod_eq_inv_abs_norm hz,Algebra.norm_natCast]
  simp [abs_of_nonneg (show 0 ≤ (c:ℚ)^finrank ℚ K by positivity)]

end BoundaryDomains.Bounds.LogPotential
