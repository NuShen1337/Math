import Paper.Bounds.SchurArithmetic.ArithmeticBounds
import Paper.Bounds.SchurTest.PositiveBlock
import Paper.Bounds.SchurTest.RealScreen

/-! # Correctness, rejection witnesses and polynomial bit bounds for the decision procedure -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V]

theorem certified_inspect (h : (pack M).IsHermitian) {order : List V}
    (hc : ∀ i, i ∈ order) :
    (inspect M order = true ↔ (pack M).PosSemidef) ∧
    (inspect M order = false → ∃ x : V → ℂ,
      (∀ i, Coeff.gaussian.admits (x i)) ∧ quad (pack M) x < 0) ∧
    ∀ xs : List V,
      (inspect M xs = true → (principal (pack M) (pivots M xs)).PosDef) ∧
      inputBits (sweep M xs) ≤ stateBits (Fintype.card V) (inputBits M) ∧
      ∀ k i j, ∀ t ∈ work (sweep M xs) k i j,
        Fits t (workBits (Fintype.card V) (inputBits M)) ∧
        width t.value ≤ workBits (Fintype.card V) (inputBits M) := by
  exact ⟨inspect_iff h hc,reject_coordinates h order,fun xs =>
    ⟨positive_block h,state_bound h xs,fun k i j _ ht => work_size h xs k i j ht⟩⟩

theorem certified_check {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (h : A.IsSymm) :
    (check A = true ↔ (A.map (Rat.castHom ℂ)).PosSemidef) ∧
    (check A = false → ∃ x : Fin d → ℚ, x ⬝ᵥ A *ᵥ x < 0) ∧
    ∀ xs : List (Fin d),
      inputBits (sweep (A,0) xs) ≤ stateBits d (inputBits (A,0)) ∧
      ∀ k i j, ∀ t ∈ work (sweep (A,0) xs) k i j,
        Fits t (workBits d (inputBits (A,0))) ∧
        width t.value ≤ workBits d (inputBits (A,0)) := by
  have hs := (certified_inspect (real_hermitian h)
    (order := List.finRange d) (by simp)).2.2
  rw [Fintype.card_fin] at hs
  exact ⟨check_iff h,rational_rejection h,fun xs => (hs xs).2⟩

end BoundaryDomains.Bounds.Schur
