import Theoretical.Compiler.CompilerPipeline
import Theoretical.Compiler.CompilerMatrix

/-!
# Full fixed-graph compiler with generated pins and actual mixed matrices

This file specializes the matrix bridge to the source's fixed 256-dimensional
negacyclic quotient, concrete NAND graph, complete CNF list, and generated
base-four pins. Public padding and row/column tape data remain arbitrary.
Completeness, every-answer extraction, and the existential equivalence are
proved for the actual matrix relation and all original integer coefficients.
-/
namespace NuSeal.Compiler

open RingEncoding CompilerMixing CompilerMatrix

abbrev PinnedProgram.MatrixRow {n m : Nat} (p : PinnedProgram n m) (B : Nat) (U : Type*) :=
  CoreRow p.Variable p.ClauseIndex (p.PinIndex B) ⊕ U

abbrev PinnedProgram.MatrixColumn {n m : Nat} (p : PinnedProgram n m)
    (B : Nat) (U W : Type*) := FullColumn p.Variable (p.PinIndex B) (U ⊕ W)

abbrev PinnedProgram.MatrixAnswer {n m : Nat} (p : PinnedProgram n m)
    (B : Nat) (U W : Type*) := p.MatrixColumn B U W → Fin 256 → Int

/-- Concrete quotient-ring matrix, obtained from the program's complete clause
list and generated pins, padded by `[I | Z]`, then publicly mixed. -/
noncomputable def PinnedProgram.publicMatrix {n m q : Nat} [Fact (1 < q)]
    (p : PinnedProgram n m) (B : Nat) {U W : Type*} [DecidableEq U]
    (Z : Matrix U W (Rq q 256))
    (steps : List (RowShearStep (Rq q 256) (p.MatrixRow B U)))
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) :
    Matrix (p.MatrixRow B U) (p.MatrixColumn B U W) (Rq q 256) :=
  mixedMatrix steps pi signs (unmixedMatrix p.clauseTable Z)

/-- The target undergoes exactly the same chronological row additions. -/
noncomputable def PinnedProgram.publicTarget {n m q : Nat} [Fact (1 < q)]
    (p : PinnedProgram n m) (B : Nat) {U : Type*} [DecidableEq U]
    (steps : List (RowShearStep (Rq q 256) (p.MatrixRow B U))) :
    p.MatrixRow B U → Rq q 256 :=
  applyRowShears steps (unmixedTarget (pinProfile (p.pinRemainder B)))

/-- The actual mixed matrix equation and the full unreduced coefficient norm. -/
def PinnedProgram.MatrixComp {n m q : Nat} [Fact (1 < q)]
    (p : PinnedProgram n m) (B : Nat) {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U]
    (Z : Matrix U W (Rq q 256))
    (steps : List (RowShearStep (Rq q 256) (p.MatrixRow B U)))
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) (z : p.MatrixAnswer B U W) : Prop :=
  EncodedShortRelation (by decide) B (p.publicMatrix B Z steps pi signs)
    (p.publicTarget B steps) z

/-- Evaluate the program, emit the unique slacks/generated pins/zero filler,
then apply the tape's signed module-column permutation. -/
def PinnedProgram.MatrixFwd {n m : Nat} (p : PinnedProgram n m) (B : Nat) (U W : Type*)
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) (x : Fin n → Bool) : p.MatrixAnswer B U W :=
  signedPermute pi signs (answerVector (p.Fwd B (U ⊕ W) x))

/-- Unmix arbitrary integer answer coordinates and read the actual input wires. -/
def PinnedProgram.MatrixExt {n m : Nat} (p : PinnedProgram n m) (B : Nat) {U W : Type*}
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) (z : p.MatrixAnswer B U W) : Fin n → Bool :=
  p.Ext B (vectorAnswer (signedUnpermute pi signs z))

/-- Matrix soundness first recovers the existing coefficient verifier. -/
theorem PinnedProgram.MatrixComp_to_Comp {n m q : Nat} [Fact (1 < q)]
    (p : PinnedProgram n m) (B : Nat) {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U]
    (Z : Matrix U W (Rq q 256))
    (steps : List (RowShearStep (Rq q 256) (p.MatrixRow B U)))
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) (z : p.MatrixAnswer B U W)
    (hz : p.MatrixComp B Z steps pi signs z) :
    p.Comp B q (vectorAnswer (signedUnpermute pi signs z)) := by
  have h := (mixed_relation_iff (by decide) p.clauseTable
    (pinProfile (p.pinRemainder B)) B Z steps pi signs z).mp hz
  exact h.1

/-- Every accepting input generates a valid answer to the actual mixed matrix. -/
theorem PinnedProgram.MatrixFwd_complete {n m q : Nat} [Fact (1 < q)]
    (p : PinnedProgram n m) (B : Nat) {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U]
    (Z : Matrix U W (Rq q 256))
    (steps : List (RowShearStep (Rq q 256) (p.MatrixRow B U)))
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) (x : Fin n → Bool)
    (hx : p.Accepts x) (hB : p.booleanCount ≤ B ^ 2) :
    p.MatrixComp B Z steps pi signs (p.MatrixFwd B U W pi signs x) := by
  apply forward_mixed_relation
  · intro c
    exact p.forward_satisfies x hx (p.clauses.get c) (List.get_mem _ _)
  · exact p.generated_budget B hB

/-- The full original graph every-answer property for actual quotient-ring
matrices. Neither the witness nor any row coefficient is restricted to an
honestly generated forward answer or a unit. -/
theorem PinnedProgram.matrix_every_answer_Ext {n m q : Nat} [Fact (1 < q)]
    (p : PinnedProgram n m) (B : Nat) {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U]
    (hB : p.booleanCount ≤ B ^ 2) (hq : 2 * B + 1 < q) (hq4 : 4 < q)
    (Z : Matrix U W (Rq q 256))
    (steps : List (RowShearStep (Rq q 256) (p.MatrixRow B U)))
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) (z : p.MatrixAnswer B U W)
    (hz : p.MatrixComp B Z steps pi signs z) : p.Accepts (p.MatrixExt B pi signs z) := by
  exact p.every_answer_Ext B q hB hq hq4 _ (p.MatrixComp_to_Comp B Z steps pi signs z hz)

/-- Inverting public column mixing after forward compilation recovers the exact
input, independently of whether that input is accepting. -/
theorem PinnedProgram.MatrixExt_MatrixFwd {n m : Nat}
    (p : PinnedProgram n m) (B : Nat) (U W : Type*)
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) (x : Fin n → Bool) :
    p.MatrixExt B pi signs (p.MatrixFwd B U W pi signs x) = x := by
  unfold MatrixExt MatrixFwd
  rw [signedUnpermute_signedPermute, vectorAnswer_answerVector, p.Ext_Fwd]

/-- Exact search-existence bridge, derived from the explicit forward and
extractor algorithms for the generated mixed quotient-ring matrix. -/
theorem PinnedProgram.matrixComp_iff_accepts {n m q : Nat} [Fact (1 < q)]
    (p : PinnedProgram n m) (B : Nat) {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U]
    (hB : p.booleanCount ≤ B ^ 2) (hq : 2 * B + 1 < q) (hq4 : 4 < q)
    (Z : Matrix U W (Rq q 256))
    (steps : List (RowShearStep (Rq q 256) (p.MatrixRow B U)))
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) :
    (∃ z : p.MatrixAnswer B U W, p.MatrixComp B Z steps pi signs z) ↔ ∃ x, p.Accepts x := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨p.MatrixExt B pi signs z,
      p.matrix_every_answer_Ext B hB hq hq4 Z steps pi signs z hz⟩
  · rintro ⟨x, hx⟩
    exact ⟨p.MatrixFwd B U W pi signs x, p.MatrixFwd_complete B Z steps pi signs x hx hB⟩

/-- The original compiler's complete public relation is displayed as the actual
matrix equation, with integer coefficient norms kept outside the quotient. -/
theorem PinnedProgram.MatrixComp_iff_equation {n m q : Nat} [Fact (1 < q)]
    (p : PinnedProgram n m) (B : Nat) {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U]
    (Z : Matrix U W (Rq q 256))
    (steps : List (RowShearStep (Rq q 256) (p.MatrixRow B U)))
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) (z : p.MatrixAnswer B U W) :
    p.MatrixComp B Z steps pi signs z ↔
      (p.publicMatrix B Z steps pi signs).mulVec (fun j => encode (by decide) (z j)) =
        p.publicTarget B steps ∧ coefficientNormSq z ≤ (B : Int) ^ 2 := Iff.rfl

/-- Squared-norm equality for the generated full forward matrix answer. -/
theorem PinnedProgram.MatrixFwd_normSq {n m : Nat} (p : PinnedProgram n m)
    (B : Nat) {U W : Type*} [Fintype U] [Fintype W]
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) (x : Fin n → Bool)
    (hB : p.booleanCount ≤ B ^ 2) :
    coefficientNormSq (p.MatrixFwd B U W pi signs x) = (B : Int) ^ 2 := by
  rw [MatrixFwd, signedPermute_coefficientNormSq, answerVector_normSq, Fwd, forward_norm]
  exact (add_comm _ _).trans (p.generated_budget B hB)

/-- Existential equivalence stated directly with matrix multiplication and the
integer coefficient norm, without an intermediate relation predicate. -/
theorem PinnedProgram.matrix_equation_iff_accepts {n m q : Nat} [Fact (1 < q)]
    (p : PinnedProgram n m) (B : Nat) {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U]
    (hB : p.booleanCount ≤ B ^ 2) (hq : 2 * B + 1 < q) (hq4 : 4 < q)
    (Z : Matrix U W (Rq q 256))
    (steps : List (RowShearStep (Rq q 256) (p.MatrixRow B U)))
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) :
    (∃ z : p.MatrixAnswer B U W,
      (p.publicMatrix B Z steps pi signs).mulVec (fun j => encode (by decide) (z j)) =
        p.publicTarget B steps ∧ coefficientNormSq z ≤ (B : Int) ^ 2) ↔
      ∃ x, p.Accepts x :=
  p.matrixComp_iff_accepts B hB hq hq4 Z steps pi signs

end NuSeal.Compiler
