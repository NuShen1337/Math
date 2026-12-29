import Theoretical.Foundations.MagicSquare.PauliPairs

/-! # Hermitian involutions and the exceptional last column -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

theorem board_star (p : Fin 3 × Fin 3) : (board p)ᴴ = board p := by
  obtain ⟨i,j⟩ := p
  obtain ⟨hx,hy,hz⟩ := pauli_star
  fin_cases i <;> fin_cases j <;> simp [board,tensor_star,hx,hy,hz]

theorem board_square (p : Fin 3 × Fin 3) : board p * board p = 1 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨hx,hy,hz⟩ := pauli_squares
  fin_cases i <;> fin_cases j <;> simp [board,tensor_mul,hx,hy,hz,tensor_one]

theorem observable_star (c : Context) (i : Fin 3) : (observable c i)ᴴ = observable c i :=
  board_star (cell c i)

theorem observable_square (c : Context) (i : Fin 3) : observable c i * observable c i = 1 :=
  board_square (cell c i)

theorem initial_pair (c : Context) :
    observable c 0 * observable c 1 = withSign (oddLine c) (observable c 2) := by
  rcases c with i|j
  · fin_cases i
    · exact (tensor_mul X 1 1 X).trans (by rw [mul_one,one_mul]; rfl)
    · exact (tensor_mul 1 Z Z 1).trans (by rw [one_mul,mul_one]; rfl)
    · exact two_crossings
  · fin_cases j
    · exact (tensor_mul X 1 1 Z).trans (by rw [mul_one,one_mul]; rfl)
    · exact (tensor_mul 1 X Z 1).trans (by rw [one_mul,mul_one]; rfl)
    · exact last_crossing

theorem line_parity (c : Context) :
    observable c 0 * observable c 1 * observable c 2 = withSign (oddLine c) 1 := by
  rw [initial_pair]
  cases oddLine c <;> simp [withSign,observable_square]

theorem first_commute (c : Context) : Commute (observable c 0) (observable c 1) := by
  have he := congrArg Matrix.conjTranspose (initial_pair c)
  rw [conjTranspose_mul,observable_star,observable_star] at he
  have hs : (withSign (oddLine c) (observable c 2))ᴴ = withSign (oddLine c) (observable c 2) := by
    cases oddLine c <;> simp [withSign,observable_star]
  exact (initial_pair c).trans (he.trans hs).symm

theorem third_equals (c : Context) :
    observable c 2 = withSign (oddLine c) (observable c 0 * observable c 1) := by
  rw [initial_pair]
  cases oddLine c <;> simp [withSign]

theorem line_commute (c : Context) (i j : Fin 3) :
    Commute (observable c i) (observable c j) := by
  have ha := first_commute c
  have hb : Commute (observable c 0) (observable c 2) := by
    rw [third_equals]
    have h := (Commute.refl _).mul_right ha
    cases oddLine c
    · exact h
    · exact h.neg_right
  have hc : Commute (observable c 1) (observable c 2) := by
    rw [third_equals]
    have h := ha.symm.mul_right (Commute.refl _)
    cases oddLine c
    · exact h
    · exact h.neg_right
  fin_cases i <;> fin_cases j <;>
    first | exact Commute.refl _ | exact ha | exact hb | exact hc |
      exact ha.symm | exact hb.symm | exact hc.symm

end BoundaryDomains.Magic
