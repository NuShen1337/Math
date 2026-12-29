import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Theoretical.Bounds.Heights.HeightEmbeddings

/-! # The finite part of a tuple height is an inverse ideal norm -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L]
variable [Algebra K L]

variable {ι : Type}

theorem tuple_nonzero {x : ι → 𝓞 K} (hx : x ≠ 0) :
    (fun i => (x i : K)) ≠ 0 := by
  intro h
  exact hx (funext fun i => Subtype.ext (congrFun h i))

theorem integral_extension (x : 𝓞 K) :
    (algebraMap (𝓞 K) (𝓞 L) x : L) = algebraMap K L (x : K) := by
  rfl

variable [NumberField K] [NumberField L]

theorem finite_tower [Finite ι] [FiniteDimensional K L] {x : ι → 𝓞 K} (hx : x ≠ 0) :
    (∏ᶠ v : FinitePlace L, ⨆ i, v (algebraMap K L (x i : K))) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ^ finrank K L := by
  let y := fun i => algebraMap (𝓞 K) (𝓞 L) (x i)
  have hy : y ≠ 0 := by
    intro h
    apply tuple_nonzero hx
    ext i
    apply (algebraMap K L).injective
    rw [← integral_extension]
    change (y i : L) = algebraMap K L 0
    rw [h]
    simp
  have h₁ := absNorm_mul_finprod_finitePlace_eq_one hy
  have h₂ := absNorm_mul_finprod_finitePlace_eq_one hx
  have h₃ := congrArg (fun z : ℝ => z ^ finrank K L) h₂
  simp only [mul_pow,one_pow] at h₃
  have hr : Set.range y = (algebraMap (𝓞 K) (𝓞 L)) '' Set.range x := by
    rw [← Set.range_comp]; rfl
  rw [hr,← Ideal.map_span,Ideal.absNorm_algebraMap,← IsFractionRing.finrank_eq
    (𝓞 K) K (𝓞 L) L,Nat.cast_pow] at h₁
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h₃) (h₁.trans h₃.symm)

end BoundaryDomains.Bounds.LogPotential
