import Statement.Inverse.Comparison.SupportCutData

/-! # Positivity of the matrix trace of a projection -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem tau_sum (ht : Tracial.FiniteFactor τ) [Fintype I] (f : I → R) :
    τ (∑ i, f i) = ∑ i, τ (f i) := by
  have hz := ht.normalized 0
  rw [map_zero] at hz
  let g : R →+ ℂ := ⟨⟨τ,hz⟩,ht.additive⟩
  exact map_sum g f univ

theorem gram_trace_nonneg (ht : Tracial.FiniteFactor τ) [Fintype I] [Fintype J]
    (A : Matrix J I R) : 0 ≤ mtrace τ (Aᴴ*A) := by
  unfold mtrace
  apply sum_nonneg
  intro i _
  rw [Matrix.mul_apply,tau_sum ht,Complex.re_sum]
  exact sum_nonneg fun j _ => ht.nonneg (A j i)

theorem projection_trace_nonneg (ht : Tracial.FiniteFactor τ) [Fintype I]
    {P : Matrix I I R} (hp : Proj P) : 0 ≤ mtrace τ P := by
  have h := gram_trace_nonneg ht P
  rwa [hp.1,hp.2] at h

end BoundaryDomains.RankRing
