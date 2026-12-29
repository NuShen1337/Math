import Statement.Bounds.Budget.ChargeMaps

/-! # Real coordinates of the off-diagonal adjoint-paired blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix
open scoped Matrix Classical

variable {V : Type} [Fintype V]

/-- One real number per ordered off-diagonal scalar position. -/
abbrev PairIndex (r : V → ℕ) :=
  Σ i : V, Σ j : {j : V // j ≠ i}, Fin (r i) × Fin (r j.val)

def pairCode (r : V → ℕ) : EdgeSpace r →ₗ[ℝ] (PairIndex r → ℝ) where
  toFun y := fun ⟨i,j,a,b⟩ =>
    (y ⟨i,j.val,a,b⟩).re + (y ⟨i,j.val,a,b⟩).im
  map_add' x y := by
    ext ⟨i,j,a,b⟩
    simp
    ring
  map_smul' u y := by
    ext ⟨i,j,a,b⟩
    simp
    ring

/-- Embedded Hermitian variables whose complementary component is zero. -/
def cornerCode {d n : ℕ} (U : Block ℂ d n) : Herm n →ₗ[ℝ] Herm d :=
  code d ∘ₗ sandwich U ∘ₗ unpack n

end BoundaryDomains.Bounds.Budget
