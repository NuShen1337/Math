import Theoretical.Inverse.TracePadding.CutDecomposition
import Theoretical.Inverse.TracePadding.CountCuts

/-! # All scalar spectral sums follow from the strict cut identity -/

noncomputable section
namespace BoundaryDomains.Program

open Finset Filter Topology Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} {d k m n : ℕ} {F : Coeff}
variable {A : Square d} {B : Square m} {Y : Square n}

theorem padded_spectrum (he : d*k + m=n)
    (hc : ∀ t, 0 ≤ t → badCount Y t = badCount A t * k + badCount B t) (f : ℝ → ℝ) :
    singularTotal Y f = singularTotal A f*k + singularTotal B f := by
  let s : Finset ℝ :=
    (univ.image fun i => Real.sqrt (squaredValues A i)) ∪
    (univ.image fun i => Real.sqrt (squaredValues B i)) ∪
    (univ.image fun i => Real.sqrt (squaredValues Y i))
  have h₁ (i) : Real.sqrt (squaredValues A i) ∈ s :=
    mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have h₂ (i) : Real.sqrt (squaredValues B i) ∈ s :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have h₃ (i) : Real.sqrt (squaredValues Y i) ∈ s :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  choose q hq hr using below_support s
  rw [total_expansion hq hr h₁,total_expansion hq hr h₂,total_expansion hq hr h₃,
    sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [padded_higher he hc,padded_higher he hc]
  ring

end BoundaryDomains.Program
