import Theoretical.Bounds.HeightBase.EmbeddingDegree

/-! # The archimedean factor of a height under base change -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L]

variable {ι : Type}

theorem arch_product (x : ι → K) :
    (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) =
      ∏ φ : K →+* ℂ, (⨆ i, ‖φ (x i)‖) := by
  rw [← prod_fiberwise univ InfinitePlace.mk (fun φ : K →+* ℂ => (⨆ i, ‖φ (x i)‖))]
  refine prod_congr rfl fun v _ => ?_
  have he (φ : K →+* ℂ) (hφ : φ ∈ univ.filter fun φ => InfinitePlace.mk φ = v) :
      (⨆ i, ‖φ (x i)‖) = ⨆ i, v (x i) := by
    rw [← (mem_filter.mp hφ).2]
    exact iSup_congr fun i => (InfinitePlace.apply _ _).symm
  rw [prod_congr rfl he,prod_const,InfinitePlace.card_filter_mk_eq]

theorem arch_tower (x : ι → K) :
    (∏ v : InfinitePlace L, (⨆ i, v (algebraMap K L (x i))) ^ v.mult) =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ finrank K L := by
  rw [arch_product (fun i => algebraMap K L (x i)),arch_product]
  exact extension_product (L:=L) (fun φ : K →+* ℂ => (⨆ i, ‖φ (x i)‖))

end BoundaryDomains.Bounds.LogPotential
