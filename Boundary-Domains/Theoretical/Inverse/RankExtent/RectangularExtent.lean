import Theoretical.Inverse.RankIdeal.RankRepetition
import Theoretical.Inverse.RankIdeal.StarBlocks
import Theoretical.Inverse.RankIdeal.RankLaws

/-! # A full row block in every complex rank quotient -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] {D : Tower}

theorem rectangular_cap (A : Matrix I J D.Space) :
    D.rk A ≤ ((min (Fintype.card I) (Fintype.card J) : ℕ) : ℝ) := by
  have h := rk_mul_left (1 : Matrix I I D.Space) A
  have g := rk_mul_right A (1 : Matrix J J D.Space)
  rw [Matrix.one_mul,rk_one] at h
  rw [Matrix.mul_one,rk_one] at g
  rw [Nat.cast_min]
  exact le_min h g

theorem full_row (D : Tower) (h : Fintype.card I ≤ Fintype.card J) :
    ∃ A : Matrix I J D.Space, A*Aᴴ=1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let A : Matrix I J D.Space := Matrix.of (fun i j => if j=e i then 1 else 0)
  refine ⟨A,?_⟩
  ext i j
  simp [A,Matrix.mul_apply,Matrix.one_apply,ite_mul]
  split_ifs <;> simp

end BoundaryDomains.RankRing
