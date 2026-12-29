import Statement.Foundations.Alternation.FoldData
import Theoretical.Foundations.Tables.Compactness
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # Adding a finite orthogonal family and tracking all coefficients -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {P Q : Table V d} {s r : Finset V}

theorem family_projection (hp : ∀ v ∈ s, IsProjection (P v))
    (ho : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → P u * P v = 0) :
    IsProjection (∑ v ∈ s, P v) := by
  constructor
  · rw [conjTranspose_sum]
    exact sum_congr rfl fun v hv => (hp v hv).hermitian
  · rw [sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [mul_sum,sum_eq_single_of_mem u hu, (hp u hu).idem]
    exact fun v hv h => ho u hu v hv (Ne.symm h)

theorem family_rank (hp : ∀ v ∈ s, IsProjection (P v))
    (ho : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → P u * P v = 0) :
    (∑ v ∈ s, P v).rank = ∑ v ∈ s, (P v).rank := by
  have he := (family_projection hp ho).trace_eq_rank
  rw [trace_sum] at he
  have he' := he.symm.trans (sum_congr rfl fun v hv => (hp v hv).trace_eq_rank)
  exact_mod_cast he'

theorem family_cross (h : ∀ u ∈ s, ∀ v ∈ r, P u * Q v = 0) :
    (∑ u ∈ s, P u) * (∑ v ∈ r, Q v) = 0 := by
  rw [sum_mul]
  refine sum_eq_zero fun u hu => ?_
  rw [mul_sum]
  exact sum_eq_zero (h u hu)

theorem family_entries (h : ∀ v, ∀ i j, F.admits (P v i j)) (s : Finset V) (i j : Fin d) :
    F.admits ((∑ v ∈ s, P v) i j) := by
  rw [Matrix.sum_apply]
  obtain ⟨K,hK⟩ := F.subfield
  exact (hK _).mp (K.sum_mem fun v _ => (hK _).mpr (h v i j))

end BoundaryDomains.Flips
