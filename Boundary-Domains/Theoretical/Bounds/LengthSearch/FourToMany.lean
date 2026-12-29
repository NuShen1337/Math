import Theoretical.Bounds.LengthForms.FiveVariables
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Four coordinates in an arbitrary positive diagonal rational form -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix

variable {d n : ℕ} {M : Block ℚ d d} {a : ℚ}

theorem diagonal_length (meyer : MeyerDiagonal) (hd : 4 ≤ d)
    (b : Fin d → ℚ) (hb : ∀ i, 0 < b i) (ha : 0 < a) :
    ∃ x : Fin d → ℚ, (∑ i, b i * (x i * x i)) = a := by
  let f := Fin.castLE hd
  obtain ⟨u,v,w,t,he⟩ := represent_four meyer (hb (f 0)) (hb (f 1))
    (hb (f 2)) (hb (f 3)) ha
  let z : Fin 4 → ℚ := ![u,v,w,t]
  let x : Fin d → ℚ := fun i => if h : i.val < 4 then z ⟨i.val,h⟩ else 0
  have h : (∑ i : Fin 4, b (f i) * (z i * z i)) = ∑ j, b j * (x j * x j) := by
    refine Fintype.sum_of_injective f (Fin.castLE_injective hd) _ _ ?_ ?_
    · intro j hj
      have hn : ¬ j.val < 4 := fun h => hj ⟨⟨j.val,h⟩,rfl⟩
      simp [x,hn]
    intro i
    simp [x,f,i.isLt]
  refine ⟨x,h.symm.trans ?_⟩
  simp only [Fin.sum_univ_succ,z,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp only [sq] at he
  exact he

end BoundaryDomains.Bounds.Bag
