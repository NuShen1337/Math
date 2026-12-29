import Theoretical.Bounds.SchurTest.AcceptedBlock
import Theoretical.Bounds.Schur.NestedDeterminant

/-! # Only positive pivots enter the nonsingular block of a successful prefix -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V]

theorem positive_block (h : (pack M).IsHermitian) {xs : List V} (hs : inspect M xs = true) :
    (principal (pack M) (pivots M xs)).PosDef := by
  exact (block_psd h hs).posDef_iff_det_ne_zero.mpr (sweep_identity h xs).1

theorem pivot_cases (M : Data V) (xs : List V) (k : V)
    (hs : inspect M (xs ++ [k]) = true) :
    let N := sweep M xs
    (0 < N.1 k k ∧ pivots M (xs ++ [k]) = k :: pivots M xs) ∨
    (N.1 k k = 0 ∧ (∀ j, pack N k j = 0) ∧ sweep M (xs ++ [k]) = N ∧
      pivots M (xs ++ [k]) = pivots M xs) := by
  have ht := tail_inspected M xs [k] hs
  rw [inspect,Bool.and_eq_true] at ht
  have hk := (gate_iff _ _).mp ht.1
  dsimp only
  rw [pivots_append]
  by_cases hp : (sweep M xs).1 k k = 0
  · right
    refine ⟨hp,hk.2 hp,?_,by simp [hp]⟩
    rw [sweep_append]
    change step (sweep M xs) k = _
    simp [step,hp]
  · exact Or.inl ⟨lt_of_le_of_ne hk.1 (Ne.symm hp),by simp [hp]⟩

end BoundaryDomains.Bounds.Schur
