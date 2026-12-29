import Theoretical.Bounds.HeightBase.RelativeHeight
import Theoretical.Bounds.PrimitivePrice.DenominatorProduct

/-! # The primitive factorization after summing over all places -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K]
open Polynomial
variable {p : ℤ[X]} {ι : Type}

theorem height_product [Fintype ι] {c : ℕ} {x : ι → K}
    (hc : 0 < c) (hp : p.IsPrimitive)
    (he : p.map (Int.castRingHom K) = C (c:K) * ∏ i, (X - C (x i))) :
    (∏ i, mulHeight₁ (x i)) =
      (∏ v : InfinitePlace K, (∏ i, max (v (x i)) 1) ^ v.mult) * (c:ℝ)^finrank ℚ K := by
  simp only [NumberField.mulHeight₁_eq,prod_mul_distrib,denominator_product hc hp he]
  rw [prod_comm]
  simp only [prod_pow]

theorem complex_places [Fintype ι] (f : ι → K →+* L)
    (h : ∀ ψ : L →+* ℂ, Function.Bijective (fun i => ψ.comp (f i))) (x : K)
    (v : InfinitePlace L) :
    (∏ i, max (v (f i x)) 1) = ∏ φ : K →+* ℂ, max ‖φ x‖ 1 := by
  obtain ⟨_,ψ,rfl⟩ := v
  exact Fintype.prod_equiv (Equiv.ofBijective _ (h ψ)) _ _ fun i => rfl

variable [NumberField L]

theorem place_product [Fintype ι] {c : ℕ} (f : ι → K →+* L)
    (h : ∀ ψ : L →+* ℂ, Function.Bijective (fun i => ψ.comp (f i))) (x : K)
    (hc : 0 < c) (hp : p.IsPrimitive)
    (he : p.map (Int.castRingHom L) = C (c:L) * ∏ i, (X - C (f i x))) :
    (∏ i, mulHeight₁ (f i x)) =
      ((c:ℝ) * ∏ φ : K →+* ℂ, max ‖φ x‖ 1) ^ finrank ℚ L := by
  rw [height_product (x:=fun i => f i x) hc hp he]
  simp only [complex_places f h x,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]
  rw [mul_comm,mul_pow]

end BoundaryDomains.Bounds.LogPotential
