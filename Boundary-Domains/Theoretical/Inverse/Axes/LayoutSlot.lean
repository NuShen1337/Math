import Statement.Inverse.Compiler.LayoutData

/-! # The two unused active axes are the least remaining indices -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem rest_avoids (p : AxisPair) (i : Fin 9) :
    p.rest i ≠ p.src ∧ p.rest i ≠ p.dst := by
  have h : p.rest i ∈ ({p.src,p.dst}ᶜ : Finset Axis) :=
    Finset.orderEmbOfFin_mem _ _ i
  simpa using h

theorem rest_first (i : Fin 7) : 0 ≠ Fin.natAdd 2 i ∧ 1 ≠ Fin.natAdd 2 i := by
  fin_cases i <;> decide

theorem place_injective (p : AxisPair) : Function.Injective p.place := by
  have h (i : Fin 9) := (rest_avoids p i).1
  have g (i : Fin 9) := (rest_avoids p i).2
  have hu (i : Fin 7) := (rest_first i).1
  have hv (i : Fin 7) := (rest_first i).2
  rintro (⟨_|_,_|_⟩|i) (⟨_|_,_|_⟩|j) he <;>
    simp_all [AxisPair.place,p.rest.injective.eq_iff,p.distinct,p.distinct.symm,
      Ne.symm (h _),Ne.symm (g _),Ne.symm (hu _),Ne.symm (hv _)]
  exact Fin.ext (Nat.add_left_cancel (show 2 + i.val = 2 + j.val from congrArg Fin.val he))

theorem place_bijective (p : AxisPair) : Function.Bijective p.place := by
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨place_injective p,
    by simp [Reader.Slot,Answer,Axis,Fintype.card_sum,Fintype.card_prod]⟩

theorem extra_card : Fintype.card Extra = 5 := by
  have hp : Fintype.card Reader.Prompt = 6 := by decide
  rw [show Fintype.card Extra = Fintype.card Reader.Prompt -
    Fintype.card {s : Reader.Prompt // s = .r₁} from Fintype.card_subtype_compl (fun s : Reader.Prompt => s = .r₁)]
  rw [hp,Fintype.card_subtype_eq]

end BoundaryDomains.Compiler
