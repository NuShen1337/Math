import Statement.Inverse.EffectiveSharp.SharpCompiler
import Theoretical.Inverse.EffectiveSharp.RecordedEquality
import Theoretical.Inverse.EffectiveSharp.LocalComparison

/-! # Counting the budget and recovering directed tests on the numbered graph -/

namespace BoundaryDomains.Compiler.SharpCode

variable {V J : Type} {n m : ℕ}

theorem named_iff (L : J → Row V) [DecidableEq (Core L)] [DecidableEq (Trial L)]
    (x y : NamedSharp L) : named L x y = true ↔ sharpEdge L x y := by
  rcases x with a|j
  · rcases y with b|j
    · rw [named,control_eq,tests_eq]
      rfl
    · exact data_eq (Tsite L j) (Wsite L j) a
  · simp [named,sharpEdge]

theorem directed_iff (L : J → Row V) [DecidableEq (Core L)] [DecidableEq (Trial L)]
    (B : ℕ) (x y : Sharp L B) : directed L B x y = true ↔ sharpGraph L B x y := by
  rw [directed,named_iff,name_eq]
  rfl

variable (eV : V ≃ Fin n) (eJ : J ≃ Fin m) (L : J → Row V) (B : ℕ)

theorem stamps_eq [Fintype J] : stamps eV eJ L = amount L := by
  symm
  exact (Fintype.card_congr (stampIndex eV eJ L)).trans (Fintype.card_fin _)

set_option synthInstance.maxSize 2048 in
theorem ordered_iff (i j : Fin (size eV eJ L B)) :
    orderedBit eV eJ L B i j = true ↔
      sharpGraph L B (decode eV eJ L B i) (decode eV eJ L B j) := by
  let dV := eV.decidableEq
  let dJ := eJ.decidableEq
  exact directed_iff L B (decode eV eJ L B i) (decode eV eJ L B j)

theorem output_adj (i j : Fin (output eV eJ L B).n) :
    (output eV eJ L B).G.Adj i j ↔
      sharpGraph L B (decode eV eJ L B i) (decode eV eJ L B j) ∨
      sharpGraph L B (decode eV eJ L B j) (decode eV eJ L B i) := by
  change (if i = j then false else orderedBit eV eJ L B i j ||
    orderedBit eV eJ L B j i) = true ↔ _
  by_cases h : i = j
  · subst j
    simp only [ite_true,Bool.false_eq_true,sharp_no_loop,or_false]
  · rw [ite_eq_right h,Bool.or_eq_true]
    exact or_congr (ordered_iff eV eJ L B i j) (ordered_iff eV eJ L B j i)

end BoundaryDomains.Compiler.SharpCode
