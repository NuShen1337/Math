import Theoretical.Compiler.CompilerFull
import Theoretical.Compiler.CompilerParameters

/-!
# Generated original parameters close the full matrix compiler

The exact graph counts determine the original prime, width, radius, base-four
pins, identity rows, and free filler columns. All numeric and capacity side
conditions are derived here. The final every-answer and search-existence
statements have no caller-supplied no-wrap or norm-budget assumptions.
-/
namespace NuSeal.Compiler

open RingEncoding CompilerMixing CompilerMatrix

/-- Actual graph counts, never an upper bound substituted for the emitted CNF. -/
def PinnedProgram.compilerParameters {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    Parameters := ⟨N, m, p.clauses.length⟩

theorem PinnedProgram.compilerParameters_t {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    (p.compilerParameters N).t = p.booleanCount := rfl

theorem PinnedProgram.compilerParameters_remainder {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) :
    (p.compilerParameters N).remainder = p.pinRemainder (p.compilerParameters N).radius := rfl

instance PinnedProgram.generatedModulusFact {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    Fact (1 < (p.compilerParameters N).q) where
  out := by have h := (parameter_noWrap (p.compilerParameters N)).2; omega

abbrev PinnedProgram.GeneratedIdentity {n m : Nat} (p : PinnedProgram n m) (N : Nat) :=
  Fin (p.compilerParameters N).identityRows

abbrev PinnedProgram.GeneratedFiller {n m : Nat} (p : PinnedProgram n m) (N : Nat) :=
  Fin (p.compilerParameters N).fillerColumns

abbrev PinnedProgram.GeneratedRow {n m : Nat} (p : PinnedProgram n m) (N : Nat) :=
  p.MatrixRow (p.compilerParameters N).radius (p.GeneratedIdentity N)

abbrev PinnedProgram.GeneratedColumn {n m : Nat} (p : PinnedProgram n m) (N : Nat) :=
  p.MatrixColumn (p.compilerParameters N).radius (p.GeneratedIdentity N) (p.GeneratedFiller N)

abbrev PinnedProgram.GeneratedAnswer {n m : Nat} (p : PinnedProgram n m) (N : Nat) :=
  p.GeneratedColumn N → Fin 256 → Int

theorem PinnedProgram.generated_pin_card {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    Fintype.card (p.PinIndex (p.compilerParameters N).radius) =
      (p.compilerParameters N).pinCount := by
  simp only [PinnedProgram.PinIndex, Fintype.card_fin]
  rfl

theorem PinnedProgram.generated_core_row_card {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    Fintype.card (CoreRow p.Variable p.ClauseIndex (p.PinIndex (p.compilerParameters N).radius)) =
      (p.compilerParameters N).coreRows := by
  rw [core_row_count, p.variable_card, p.generated_pin_card]
  simp only [PinnedProgram.ClauseIndex, Fintype.card_fin]
  rfl

theorem PinnedProgram.generated_row_card {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    Fintype.card (p.GeneratedRow N) = (p.compilerParameters N).k := by
  change Fintype.card (CoreRow p.Variable p.ClauseIndex
    (p.PinIndex (p.compilerParameters N).radius) ⊕ Fin (p.compilerParameters N).identityRows) = _
  rw [Fintype.card_sum, p.generated_core_row_card, Fintype.card_fin]
  exact parameter_row_dimension (p.compilerParameters N)

theorem PinnedProgram.generated_column_card {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    Fintype.card (p.GeneratedColumn N) = (p.compilerParameters N).width := by
  change Fintype.card (FullColumn p.Variable (p.PinIndex (p.compilerParameters N).radius)
    (Fin (p.compilerParameters N).identityRows ⊕ Fin (p.compilerParameters N).fillerColumns)) = _
  rw [full_column_count, p.variable_card, p.generated_pin_card]
  simp only [Fintype.card_fin]
  exact parameter_column_dimension (p.compilerParameters N)

theorem PinnedProgram.generated_coefficient_card {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) :
    Fintype.card (p.GeneratedColumn N × Fin 256) = (p.compilerParameters N).coefficientCount := by
  rw [Fintype.card_prod, p.generated_column_card, Fintype.card_fin]
  exact Nat.mul_comm _ _

/-- Concrete generated matrix, already including core, `[I | Z]` padding,
and the entire supplied finite public row/column mixing tape. -/
noncomputable def PinnedProgram.generatedMatrix {n m : Nat}
    (p : PinnedProgram n m) (N : Nat)
    (Z : Matrix (p.GeneratedIdentity N) (p.GeneratedFiller N)
      (Rq (p.compilerParameters N).q 256))
    (steps : List (RowShearStep (Rq (p.compilerParameters N).q 256) (p.GeneratedRow N)))
    (pi : Equiv.Perm (p.GeneratedColumn N)) (signs : p.GeneratedColumn N → Bool) :
    Matrix (p.GeneratedRow N) (p.GeneratedColumn N) (Rq (p.compilerParameters N).q 256) :=
  p.publicMatrix (p.compilerParameters N).radius Z steps pi signs

noncomputable def PinnedProgram.generatedTarget {n m : Nat}
    (p : PinnedProgram n m) (N : Nat)
    (steps : List (RowShearStep (Rq (p.compilerParameters N).q 256) (p.GeneratedRow N))) :
    p.GeneratedRow N → Rq (p.compilerParameters N).q 256 :=
  p.publicTarget (p.compilerParameters N).radius steps

def PinnedProgram.GeneratedComp {n m : Nat}
    (p : PinnedProgram n m) (N : Nat)
    (Z : Matrix (p.GeneratedIdentity N) (p.GeneratedFiller N)
      (Rq (p.compilerParameters N).q 256))
    (steps : List (RowShearStep (Rq (p.compilerParameters N).q 256) (p.GeneratedRow N)))
    (pi : Equiv.Perm (p.GeneratedColumn N)) (signs : p.GeneratedColumn N → Bool)
    (z : p.GeneratedAnswer N) : Prop :=
  EncodedShortRelation (by decide) (p.compilerParameters N).radius
    (p.generatedMatrix N Z steps pi signs) (p.generatedTarget N steps) z

noncomputable def PinnedProgram.GeneratedFwd {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (pi : Equiv.Perm (p.GeneratedColumn N))
    (signs : p.GeneratedColumn N → Bool) (x : Fin n → Bool) : p.GeneratedAnswer N :=
  p.MatrixFwd (p.compilerParameters N).radius (p.GeneratedIdentity N) (p.GeneratedFiller N)
    pi signs x

noncomputable def PinnedProgram.GeneratedExt {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (pi : Equiv.Perm (p.GeneratedColumn N))
    (signs : p.GeneratedColumn N → Bool) (z : p.GeneratedAnswer N) : Fin n → Bool :=
  p.MatrixExt (p.compilerParameters N).radius pi signs z

/-- Forward correctness with every radius/budget condition discharged by the
original parameter generator and actual emitted graph counts. -/
theorem PinnedProgram.GeneratedFwd_complete {n m : Nat}
    (p : PinnedProgram n m) (N : Nat)
    (Z : Matrix (p.GeneratedIdentity N) (p.GeneratedFiller N)
      (Rq (p.compilerParameters N).q 256))
    (steps : List (RowShearStep (Rq (p.compilerParameters N).q 256) (p.GeneratedRow N)))
    (pi : Equiv.Perm (p.GeneratedColumn N)) (signs : p.GeneratedColumn N → Bool)
    (x : Fin n → Bool) (hx : p.Accepts x) :
    p.GeneratedComp N Z steps pi signs (p.GeneratedFwd N pi signs x) := by
  apply p.MatrixFwd_complete (p.compilerParameters N).radius Z steps pi signs x hx
  exact Nat.le_of_lt (parameter_boolean_lt_radius_sq (p.compilerParameters N))

/-- Every short integer answer to the generated mixed quotient-ring matrix
extracts to an accepting input, with no numeric side hypotheses left to assume. -/
theorem PinnedProgram.generated_every_answer_Ext {n m : Nat}
    (p : PinnedProgram n m) (N : Nat)
    (Z : Matrix (p.GeneratedIdentity N) (p.GeneratedFiller N)
      (Rq (p.compilerParameters N).q 256))
    (steps : List (RowShearStep (Rq (p.compilerParameters N).q 256) (p.GeneratedRow N)))
    (pi : Equiv.Perm (p.GeneratedColumn N)) (signs : p.GeneratedColumn N → Bool)
    (z : p.GeneratedAnswer N) (hz : p.GeneratedComp N Z steps pi signs z) :
    p.Accepts (p.GeneratedExt N pi signs z) := by
  exact p.matrix_every_answer_Ext (p.compilerParameters N).radius
    (Nat.le_of_lt (parameter_boolean_lt_radius_sq (p.compilerParameters N)))
    (parameter_noWrap (p.compilerParameters N)).1 (parameter_noWrap (p.compilerParameters N)).2
    Z steps pi signs z hz

theorem PinnedProgram.GeneratedExt_GeneratedFwd {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (pi : Equiv.Perm (p.GeneratedColumn N))
    (signs : p.GeneratedColumn N → Bool) (x : Fin n → Bool) :
    p.GeneratedExt N pi signs (p.GeneratedFwd N pi signs x) = x :=
  p.MatrixExt_MatrixFwd (p.compilerParameters N).radius _ _ pi signs x

/-- Exact existence equivalence for the fully generated original matrix family. -/
theorem PinnedProgram.generatedComp_iff_accepts {n m : Nat}
    (p : PinnedProgram n m) (N : Nat)
    (Z : Matrix (p.GeneratedIdentity N) (p.GeneratedFiller N)
      (Rq (p.compilerParameters N).q 256))
    (steps : List (RowShearStep (Rq (p.compilerParameters N).q 256) (p.GeneratedRow N)))
    (pi : Equiv.Perm (p.GeneratedColumn N)) (signs : p.GeneratedColumn N → Bool) :
    (∃ z : p.GeneratedAnswer N, p.GeneratedComp N Z steps pi signs z) ↔ ∃ x, p.Accepts x := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨p.GeneratedExt N pi signs z, p.generated_every_answer_Ext N Z steps pi signs z hz⟩
  · rintro ⟨x, hx⟩
    exact ⟨p.GeneratedFwd N pi signs x, p.GeneratedFwd_complete N Z steps pi signs x hx⟩

/-- The final bridge displayed directly with the actual generated matrix and
all integer coefficients, including all pins and both filler blocks. -/
theorem PinnedProgram.generated_matrix_equation_iff_accepts {n m : Nat}
    (p : PinnedProgram n m) (N : Nat)
    (Z : Matrix (p.GeneratedIdentity N) (p.GeneratedFiller N)
      (Rq (p.compilerParameters N).q 256))
    (steps : List (RowShearStep (Rq (p.compilerParameters N).q 256) (p.GeneratedRow N)))
    (pi : Equiv.Perm (p.GeneratedColumn N)) (signs : p.GeneratedColumn N → Bool) :
    (∃ z : p.GeneratedAnswer N,
      (p.generatedMatrix N Z steps pi signs).mulVec (fun j => encode (by decide) (z j)) =
        p.generatedTarget N steps ∧
      coefficientNormSq z ≤ ((p.compilerParameters N).radius : Int) ^ 2) ↔
      ∃ x, p.Accepts x :=
  p.generatedComp_iff_accepts N Z steps pi signs

end NuSeal.Compiler
