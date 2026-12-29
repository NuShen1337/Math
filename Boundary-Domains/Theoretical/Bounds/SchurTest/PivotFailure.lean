import Theoretical.Bounds.SchurTest.SingleColumn

/-! # Negative quadratic witnesses for failed diagonal and zero-row tests -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V] {H : Matrix V V ℂ}

variable {S : Subfield ℂ}

theorem gate_iff (M : Data V) (k : V) :
    gate M k = true ↔ 0 ≤ M.1 k k ∧ (M.1 k k = 0 → ∀ j, pack M k j = 0) := by
  simp only [gate,decide_eq_true_eq,packed_zero]

theorem zero_failure [DecidableEq V] (h : H.IsHermitian) (hz : H k k = 0) (hu : H j k ≠ 0) :
    quad H (Pi.single j 1 + Pi.single k (-(H j j + 1) / (2 * H j k))) = -1 := by
  rw [quad_shift h,quad_unit,Matrix.mulVec_single_one,Matrix.col_apply,h.apply,hz,
    zero_mul,mul_zero,Complex.zero_re,add_zero]
  have he : H j k * (-(H j j+1) / (2*H j k)) = -(H j j+1)/2 := by
    field_simp
  rw [he]
  simp
  ring

theorem failed_gate (h : (pack M).IsHermitian) (hs : ∀ i j, pack M i j ∈ S)
    (hk : gate M k ≠ true) :
    ∃ x : V → ℂ, (∀ i, x i ∈ S) ∧ quad (pack M) x < 0 := by
  classical
  by_cases hn : M.1 k k < 0
  · refine ⟨Pi.single k 1,?_,?_⟩
    · intro i
      by_cases hi : i = k <;> simp [hi]
    · rw [quad_unit,(pack_parts M k k).1]
      exact_mod_cast hn
  have he : ¬ (M.1 k k = 0 → ∀ j, pack M k j = 0) :=
    fun e => hk ((gate_iff M k).mpr ⟨le_of_not_gt hn,e⟩)
  push Not at he
  obtain ⟨hd,j,hj⟩ := he
  have hz : pack M k k = 0 := by rw [packed_diagonal h,hd,Rat.cast_zero]
  have hh : pack M j k ≠ 0 := by
    intro e
    exact hj (by rw [← h.apply k j,e,star_zero])
  let z := -(pack M j j + 1) / (2 * pack M j k)
  have hS : z ∈ S := S.div_mem (S.neg_mem (S.add_mem (hs _ _) S.one_mem))
    (S.mul_mem (by norm_num) (hs _ _))
  refine ⟨Pi.single j 1 + Pi.single k z,?_,?_⟩
  · intro i
    apply S.add_mem
    · by_cases hi : i = j <;> simp [hi]
    · by_cases hi : i = k <;> simp [hi,hS]
  · exact (zero_failure h hz hh).trans_lt (by norm_num)

end BoundaryDomains.Bounds.Schur
