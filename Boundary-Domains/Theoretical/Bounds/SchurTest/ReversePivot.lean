import Theoretical.Bounds.SchurTest.ResidualForm

/-! # Negative witnesses pull back through every successful pivot -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable {H : Matrix V V ℂ}

variable {S : Subfield ℂ}

theorem step_subfield (h : (pack M).IsHermitian) (hs : ∀ i j, pack M i j ∈ S)
    (k i j : V) : pack (step M k) i j ∈ S := by
  rw [packed_step h]
  exact S.sub_mem (hs _ _) (S.div_mem (S.mul_mem (hs _ _) (hs _ _)) (hs _ _))

variable [Fintype V]

theorem row_subfield (hs : ∀ i j, pack M i j ∈ S) {x : V → ℂ} (hx : ∀ i, x i ∈ S)
    (k : V) : (pack M *ᵥ x) k ∈ S := by
  change ∑ i, pack M k i * x i ∈ S
  apply S.sum_mem
  intro i _
  exact S.mul_mem (hs k i) (hx i)

theorem reverse_pivot (h : (pack M).IsHermitian) (hs : ∀ i j, pack M i j ∈ S)
    {x : V → ℂ} (hx : ∀ i, x i ∈ S) (k : V) :
    ∃ y : V → ℂ, (∀ i, y i ∈ S) ∧ quad (pack M) y = quad (pack (step M k)) x := by
  classical
  by_cases he : M.1 k k = 0
  · refine ⟨x,hx,?_⟩
    simp only [step,he,↓reduceIte]
  have hk : pack M k k ≠ 0 := by rw [packed_diagonal h]; exact_mod_cast he
  have hm : (pack M *ᵥ x) k ∈ S := row_subfield hs hx k
  have hz : -((pack M *ᵥ x) k) / pack M k k ∈ S := S.div_mem (S.neg_mem hm) (hs k k)
  refine ⟨_,?_,reverse_quad h k x hk⟩
  intro i
  rw [Pi.add_apply]
  apply S.add_mem (hx i)
  by_cases hi : i = k
  · subst i
    rw [Pi.single_eq_same]
    exact hz
  · rw [Pi.single_eq_of_ne hi]
    exact S.zero_mem

end BoundaryDomains.Bounds.Schur
