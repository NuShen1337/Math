import Statement.Inverse.Construction.TraceSupportData
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The algebra of uniformly bounded sequences -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

def bounded : StarSubalgebra ℂ (∀ n, Square n) where
  carrier := {X | ∃ c : ℝ, ∀ n, ‖X n‖ ≤ c}
  mul_mem' := by
    rintro X Y ⟨c,hc⟩ ⟨b,hb⟩
    exact ⟨c*b,fun n => (norm_mul_le _ _).trans
      (mul_le_mul (hc n) (hb n) (norm_nonneg _) ((norm_nonneg _).trans (hc n)))⟩
  add_mem' := by
    rintro X Y ⟨c,hc⟩ ⟨b,hb⟩
    exact ⟨c+b,fun n => (norm_add_le _ _).trans (add_le_add (hc n) (hb n))⟩
  algebraMap_mem' := by
    intro r
    refine ⟨‖r‖,fun n => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    change ‖r • (1 : Square n)‖ ≤ _
    rw [norm_smul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    by_cases h : n = 0
    · subst n
      rw [Subsingleton.elim (1 : Square 0) 0,norm_zero]
      exact zero_le_one
    · let : NeZero n := ⟨h⟩
      exact le_of_eq norm_one
  star_mem' := by
    rintro X ⟨c,hc⟩
    exact ⟨c,fun n => (norm_star (X n)).trans_le (hc n)⟩

abbrev SeqMat := ↥bounded

def null (ω : Filter ℕ) (A : SeqMat) : Prop :=
  Tendsto (fun n => hsSquare (A.val n)) ω (𝓝 0)

end BoundaryDomains.Tracial
