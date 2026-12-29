import Statement.Bounds.Schur.ComplexRows

/-! # The real-pair update is the Hermitian Schur complement -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem pack_parts (M : Data V) (i j : V) :
    ((pack M i j).re = M.1 i j) ∧ ((pack M i j).im = M.2 i j) := by
  simp [pack]

theorem packed_zero (M : Data V) (i j : V) :
    pack M i j = 0 ↔ M.1 i j = 0 ∧ M.2 i j = 0 := by
  rw [Complex.ext_iff,(pack_parts M i j).1,(pack_parts M i j).2]
  simp

theorem packed_diagonal (h : (pack M).IsHermitian) (k : V) :
    pack M k k = (M.1 k k:ℂ) := by
  have he : star (pack M k k) = pack M k k := h.apply k k
  have hh := congrArg Complex.im he
  apply Complex.ext
  · simp [(pack_parts M k k).1]
  · simp at hh ⊢
    linarith

theorem packed_step (h : (pack M).IsHermitian) (k i j : V) :
    pack (step M k) i j = pack M i j - pack M i k * pack M k j / pack M k k := by
  rw [packed_diagonal h k]
  by_cases ha : M.1 k k = 0
  · simp [step,ha]
  · simp only [step,ha,↓reduceIte,pack,of_apply]
    push_cast
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    linear_combination (M.2 i k:ℂ) * (M.2 k j:ℂ) * (M.1 k k:ℂ)⁻¹ * Complex.I_sq

theorem step_hermitian (h : (pack M).IsHermitian) (k : V) :
    (pack (step M k)).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [conjTranspose_apply,packed_step h,packed_step h,star_sub,star_div₀,star_mul,
    h.apply,h.apply,h.apply,h.apply]

end BoundaryDomains.Bounds.Schur
