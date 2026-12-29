import Theoretical.Inverse.PauliPairs.SpinSigns

/-! # Exact signed commutation and the size of the rational model -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

variable [Fintype V]

theorem generators_exact (i : V × Bool) : FixedAt partner (generators (V := V)) i := by
  rintro ⟨j,t⟩
  rcases i with ⟨i,s⟩
  cases s <;> cases t
  · simpa [generators,partner,phase_false] using diag_diag i j
  · simpa [generators,partner,eq_comm] using signed_reverse (move_diag j i)
  · simpa [generators,partner] using move_diag i j
  · simpa [generators,partner,phase_false] using move_move i j

theorem pair_dimension (V : Type) [Fintype V] : size V = 2^Fintype.card V := by
  simp [size,Bits]

theorem square_dimension (r : ℕ) : size (Fin r × Bool) = 4^r := by
  rw [pair_dimension,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm,pow_mul]
  rfl

end BoundaryDomains.Pauli
