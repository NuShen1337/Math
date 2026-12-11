import Theoretical.Compiler.CompilerCNF
import Theoretical.Compiler.CompilerMixing

/-!
# Explicit core and padded quotient-ring compiler matrices

Rows and columns have concrete sum-type layouts. Repeated literals contribute
repeated coefficients, and the padding is exactly `diag(G_core, [I | Z])`.
The connection to the coefficient verifier is proved from matrix evaluation
and the genuine power-basis quotient encoding, not a compiler interface axiom.
-/
namespace NuSeal.CompilerMatrix

open scoped BigOperators
open Compiler RingEncoding CompilerMixing

abbrev CoreColumn (V P : Type*) := V ⊕ (V ⊕ P)
abbrev CoreRow (V C P : Type*) := V ⊕ (P ⊕ C)
abbrev FullColumn (V P F : Type*) := CoreColumn V P ⊕ F

/-- Positive, negative, pin, and filler coordinates in explicit column order. -/
def answerVector {V P F K : Type*} (a : Answer V P F K) : FullColumn V P F → K → Int :=
  Sum.elim (Sum.elim a.positive (Sum.elim a.negative a.pins)) a.filler

/-- Parse an arbitrary integer column vector into the verifier's four blocks. -/
def vectorAnswer {V P F K : Type*} (v : FullColumn V P F → K → Int) : Answer V P F K where
  positive i := v (.inl (.inl i))
  negative i := v (.inl (.inr (.inl i)))
  pins p := v (.inl (.inr (.inr p)))
  filler f := v (.inr f)

@[simp] theorem vectorAnswer_answerVector {V P F K : Type*} (a : Answer V P F K) :
    vectorAnswer (answerVector a) = a := by
  cases a
  rfl

@[simp] theorem answerVector_vectorAnswer {V P F K : Type*}
    (v : FullColumn V P F → K → Int) : answerVector (vectorAnswer v) = v := by
  funext j
  rcases j with (i | i | p) | f <;> rfl

theorem answerVector_normSq {V P F K : Type*}
    [Fintype V] [Fintype P] [Fintype F] [Fintype K] (a : Answer V P F K) :
    coefficientNormSq (answerVector a) = a.normSq := by
  simp only [coefficientNormSq, Fintype.sum_sum_type, answerVector, Sum.elim_inl,
    Sum.elim_inr, Answer.normSq, Answer.pairEnergy, Answer.pinEnergy, Answer.fillerEnergy,
    energy, Finset.sum_add_distrib]
  ring

theorem vectorAnswer_normSq {V P F K : Type*}
    [Fintype V] [Fintype P] [Fintype F] [Fintype K]
    (v : FullColumn V P F → K → Int) : (vectorAnswer v).normSq = coefficientNormSq v := by
  simpa using (answerVector_normSq (vectorAnswer v)).symm

/-- Integer unit row selecting a single column. -/
def coordinateRow {J : Type*} [DecidableEq J] (selected : J) (j : J) : Int :=
  if j = selected then 1 else 0

theorem coordinateRow_dotProduct {J : Type*} [DecidableEq J] [Fintype J]
    (j : J) (v : J → Int) : dotProduct (coordinateRow j) v = v j := by
  simp [dotProduct, coordinateRow, ite_mul]

/-- A literal selects the appropriate complementary coordinate. -/
def literalColumn {V C P : Type*} (l : Literal V) : CoreColumn (ExtendedVar V C) P :=
  if l.positive then .inl (.inl l.wire) else .inr (.inl (.inl l.wire))

/-- Explicit integer coefficients. Adding unit rows counts duplicated literals
rather than accidentally collapsing them to a set. -/
def coreMatrix {V C P : Type*} [DecidableEq V] [DecidableEq C] [DecidableEq P]
    (clauses : C → Clause V) :
    Matrix (CoreRow (ExtendedVar V C) C P) (CoreColumn (ExtendedVar V C) P) Int
  | .inl i, j => coordinateRow (.inl i) j + coordinateRow (.inr (.inl i)) j
  | .inr (.inl p), j => coordinateRow (.inr (.inr p)) j
  | .inr (.inr c), j =>
      coordinateRow (literalColumn (clauses c).first) j +
      coordinateRow (literalColumn (clauses c).second) j +
      coordinateRow (literalColumn (clauses c).third) j -
      coordinateRow (.inl (.inr (c, false))) j -
      2 * coordinateRow (.inl (.inr (c, true))) j

def coreTarget {V C P : Type*} (pin : P → Int) : CoreRow V C P → Int :=
  Sum.elim (fun _ => 1) (Sum.elim pin (fun _ => 1))

/-- Evaluate the literal selected by a concrete core column. -/
theorem literalColumn_apply {V C P F K : Type*}
    (l : Literal V) (a : Answer (ExtendedVar V C) P F K) (k : K) :
    answerVector a (.inl (literalColumn l)) k =
      l.coord (fun v => a.positive (.inl v) k) (fun v => a.negative (.inl v) k) := by
  cases hl : l.positive <;> simp [literalColumn, answerVector, Literal.coord, hl]

/-- Direct evaluation of every explicitly generated core row. -/
theorem coreMatrix_mulVec {V C P F K : Type*}
    [Fintype V] [Fintype C] [Fintype P]
    [DecidableEq V] [DecidableEq C] [DecidableEq P]
    (clauses : C → Clause V) (a : Answer (ExtendedVar V C) P F K) (k : K) :
    (coreMatrix clauses).mulVec (fun j => answerVector a (.inl j) k) =
      Sum.elim (fun i => a.positive i k + a.negative i k)
        (Sum.elim (fun p => a.pins p k) (fun c => clauseRow clauses a c k)) := by
  funext i
  rcases i with i | p | c
  · simp [Matrix.mulVec, dotProduct, coreMatrix, add_mul, Finset.sum_add_distrib,
      coordinateRow, ite_mul, answerVector]
  · simp [Matrix.mulVec, dotProduct, coreMatrix, coordinateRow, ite_mul, answerVector]
  · simp only [Matrix.mulVec, dotProduct, coreMatrix, add_mul, sub_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [coordinateRow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, literalColumn_apply,
      Sum.elim_inr, clauseRow, Clause.literalSum]
    rfl

section Quotient

variable {q d : Nat} [Fact (1 < q)]

/-- Constant polynomial degree zero, in the exact basis used by the quotient. -/
def coefficientZero (hd : 0 < d) : Fin d := ⟨0, hd⟩

set_option backward.isDefEq.respectTransparency false in
theorem encode_constantCoeff (hd : 0 < d) (c : Int) :
    encode (q := q) hd (constantCoeff (coefficientZero hd) c) = (c : Rq q d) := by
  rw [encode_eq_sum]
  simp [constantCoeff, ite_mul, coefficientZero]

theorem encode_fintype_sum {J : Type*} [Fintype J] (hd : 0 < d)
    (v : J → Fin d → Int) :
    encode (q := q) hd (fun k => ∑ j, v j k) = ∑ j, encode hd (v j) := by
  simp only [encode_eq_sum, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Integer constant matrix action commutes with the actual quotient encoding. -/
theorem encode_matrix_row {I J : Type*} [Fintype J] (hd : 0 < d)
    (A : Matrix I J Int) (v : J → Fin d → Int) (i : I) :
    encode (q := q) hd (fun k => A.mulVec (fun j => v j k) i) =
      Matrix.mulVec (fun i j => (A i j : Rq q d)) (fun j => encode hd (v j)) i := by
  change encode (q := q) hd (fun k => ∑ j, A i j * v j k) =
    ∑ j, (A i j : Rq q d) * encode hd (v j)
  rw [encode_fintype_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact encode_scale hd (A i j) (v j)

/-- Any integer constant matrix equation is exactly its coefficient congruences. -/
theorem encoded_matrix_equation_iff {I J : Type*} [Fintype J] (hd : 0 < d)
    (A : Matrix I J Int) (u : I → Int) (v : J → Fin d → Int) :
    Matrix.mulVec (fun i j => (A i j : Rq q d)) (fun j => encode hd (v j)) =
      (fun i => (u i : Rq q d)) ↔
    ∀ i k, Int.ModEq (q : Int) (A.mulVec (fun j => v j k) i)
      (constantCoeff (coefficientZero hd) (u i) k) := by
  rw [funext_iff]
  constructor
  · intro h i
    have hi := h i
    rw [← encode_matrix_row hd A v i, ← encode_constantCoeff hd (u i), encode_eq_iff] at hi
    exact hi
  · intro h i
    rw [← encode_matrix_row hd A v i, ← encode_constantCoeff hd (u i), encode_eq_iff]
    exact h i

/-- Embed the generated integer core as constant polynomials. -/
noncomputable def coreRingMatrix {V C P : Type*} [DecidableEq V] [DecidableEq C] [DecidableEq P]
    (clauses : C → Clause V) :
    Matrix (CoreRow (ExtendedVar V C) C P) (CoreColumn (ExtendedVar V C) P) (Rq q d) :=
  fun i j => (coreMatrix clauses i j : Rq q d)

theorem core_ring_equation_iff {V C P F : Type*}
    [Fintype V] [Fintype C] [Fintype P]
    [DecidableEq V] [DecidableEq C] [DecidableEq P]
    (hd : 0 < d) (clauses : C → Clause V) (pin : P → Int)
    (a : Answer (ExtendedVar V C) P F (Fin d)) :
    (coreRingMatrix (q := q) (d := d) clauses).mulVec
      (fun j => encode hd (answerVector a (.inl j))) =
        (fun i => (coreTarget pin i : Rq q d)) ↔
    (∀ i k, Int.ModEq (q : Int) (a.positive i k + a.negative i k)
      (constantCoeff (coefficientZero hd) 1 k)) ∧
    (∀ p k, Int.ModEq (q : Int) (a.pins p k)
      (constantCoeff (coefficientZero hd) (pin p) k)) ∧
    (∀ c k, Int.ModEq (q : Int) (clauseRow clauses a c k)
      (constantCoeff (coefficientZero hd) 1 k)) := by
  unfold coreRingMatrix
  rw [encoded_matrix_equation_iff]
  simp only [coreMatrix_mulVec, Sum.forall, coreTarget, Sum.elim_inl, Sum.elim_inr]

/-- Exact diagonal padding by `[I | Z]`; all off-diagonal blocks are zero. -/
noncomputable def unmixedMatrix {V C P U W : Type*}
    [DecidableEq V] [DecidableEq C] [DecidableEq P] [DecidableEq U]
    (clauses : C → Clause V) (Z : Matrix U W (Rq q d)) :
    Matrix (CoreRow (ExtendedVar V C) C P ⊕ U)
      (FullColumn (ExtendedVar V C) P (U ⊕ W)) (Rq q d)
  | .inl i, .inl j => coreRingMatrix clauses i j
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr u, .inr (.inl u') => if u = u' then 1 else 0
  | .inr u, .inr (.inr w) => Z u w

noncomputable def unmixedTarget {V C P U : Type*} (pin : P → Int) :
    CoreRow V C P ⊕ U → Rq q d :=
  Sum.elim (fun i => (coreTarget pin i : Rq q d)) (fun _ => 0)

theorem unmixedMatrix_mulVec {V C P U W : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq C] [DecidableEq P] [DecidableEq U]
    (hd : 0 < d) (clauses : C → Clause V) (Z : Matrix U W (Rq q d))
    (a : Answer (ExtendedVar V C) P (U ⊕ W) (Fin d)) :
    (unmixedMatrix clauses Z).mulVec (fun j => encode hd (answerVector a j)) =
      Sum.elim ((coreRingMatrix clauses).mulVec
        (fun j => encode hd (answerVector a (.inl j))))
        (fun u => encode hd (a.filler (.inl u)) +
          ∑ w, Z u w * encode hd (a.filler (.inr w))) := by
  funext i
  cases i with
  | inl i =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, unmixedMatrix]
  | inr u =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, unmixedMatrix,
      ite_mul, answerVector]

/-- Separate the generated core equations from the independently padded rows. -/
theorem unmixed_equation_iff {V C P U W : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq C] [DecidableEq P] [DecidableEq U]
    (hd : 0 < d) (clauses : C → Clause V) (pin : P → Int)
    (Z : Matrix U W (Rq q d)) (a : Answer (ExtendedVar V C) P (U ⊕ W) (Fin d)) :
    (unmixedMatrix clauses Z).mulVec (fun j => encode hd (answerVector a j)) =
      unmixedTarget pin ↔
    ((coreRingMatrix clauses).mulVec (fun j => encode hd (answerVector a (.inl j))) =
      (fun i => (coreTarget pin i : Rq q d))) ∧
    (∀ u, encode hd (a.filler (.inl u)) +
      ∑ w, Z u w * encode hd (a.filler (.inr w)) = 0) := by
  rw [unmixedMatrix_mulVec]
  simp only [unmixedTarget, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]

/-- The entire concrete short matrix relation is exactly the compiler relation
and the extra `[I | Z]` equations. No equations are dropped in this equivalence. -/
theorem unmixed_relation_iff {V C P U W : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq C] [DecidableEq P] [DecidableEq U]
    (hd : 0 < d) (clauses : C → Clause V) (pin : P → Int) (B : Int)
    (Z : Matrix U W (Rq q d)) (a : Answer (ExtendedVar V C) P (U ⊕ W) (Fin d)) :
    EncodedShortRelation hd B (unmixedMatrix clauses Z) (unmixedTarget pin)
      (answerVector a) ↔
    compileRelation clauses pin (coefficientZero hd) (q : Int) B a ∧
    (∀ u, encode hd (a.filler (.inl u)) +
      ∑ w, Z u w * encode hd (a.filler (.inr w)) = 0) := by
  rw [EncodedShortRelation, unmixed_equation_iff, core_ring_equation_iff,
    answerVector_normSq]
  unfold compileRelation
  tauto

theorem encode_zero (hd : 0 < d) : encode (q := q) hd (fun _ => 0) = 0 := by
  simp [encode_eq_sum]

/-- Honest zero filler solves every padding row for every public `Z`. -/
theorem forward_filler {V C P U W : Type*} [Fintype W]
    (hd : 0 < d) (clauses : C → Clause V) (pin : P → Int)
    (Z : Matrix U W (Rq q d)) (x : V → Bool) (u : U) :
    encode hd ((forward (F := U ⊕ W) clauses pin (coefficientZero hd) x).filler (.inl u)) +
      ∑ w, Z u w * encode hd
        ((forward (F := U ⊕ W) clauses pin (coefficientZero hd) x).filler (.inr w)) = 0 := by
  simp [forward, encode_zero]

/-- Forward compilation into the explicit padded quotient-ring matrix. -/
theorem forward_unmixed_relation {V C P U W : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq C] [DecidableEq P] [DecidableEq U]
    (hd : 0 < d) (clauses : C → Clause V) (pin : P → Int) (B : Int)
    (Z : Matrix U W (Rq q d)) (x : V → Bool)
    (hx : ∀ c, (clauses c).eval x = true)
    (hbudget : energy pin + Fintype.card (ExtendedVar V C) = B ^ 2) :
    EncodedShortRelation hd B (unmixedMatrix clauses Z) (unmixedTarget pin)
      (answerVector (forward clauses pin (coefficientZero hd) x)) := by
  rw [unmixed_relation_iff]
  exact ⟨forward_complete clauses pin (coefficientZero hd) q B x hx hbudget,
    forward_filler hd clauses pin Z x⟩

/-- Exact transport from a mixed arbitrary answer to the generated core rows
and the complete unmixed integer budget, retaining the padding equations. -/
theorem mixed_relation_iff {V C P U W : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq C] [DecidableEq P] [DecidableEq U]
    (hd : 0 < d) (clauses : C → Clause V) (pin : P → Int) (B : Int)
    (Z : Matrix U W (Rq q d))
    (steps : List (RowShearStep (Rq q d) (CoreRow (ExtendedVar V C) C P ⊕ U)))
    (pi : Equiv.Perm (FullColumn (ExtendedVar V C) P (U ⊕ W)))
    (signs : FullColumn (ExtendedVar V C) P (U ⊕ W) → Bool)
    (z : FullColumn (ExtendedVar V C) P (U ⊕ W) → Fin d → Int) :
    EncodedShortRelation hd B (mixedMatrix steps pi signs (unmixedMatrix clauses Z))
      (applyRowShears steps (unmixedTarget pin)) z ↔
    let a := vectorAnswer (signedUnpermute pi signs z)
    compileRelation clauses pin (coefficientZero hd) (q : Int) B a ∧
    (∀ u, encode hd (a.filler (.inl u)) +
      ∑ w, Z u w * encode hd (a.filler (.inr w)) = 0) := by
  rw [mixed_encoded_relation_iff]
  simpa using unmixed_relation_iff hd clauses pin B Z
    (vectorAnswer (signedUnpermute pi signs z))

/-- The actual mixed matrix's every-answer theorem. The supplied answer need
not come from the forward map, and the public row scalars need not be units. -/
theorem mixed_every_answer_extracts {V C P U W : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq C] [DecidableEq P] [DecidableEq U]
    (hd : 0 < d) (clauses : C → Clause V) (pin : P → Int) (B : Int)
    (hB : 0 ≤ B) (hq : 2 * B + 1 < (q : Int)) (hq4 : 4 < (q : Int))
    (hpin : ∀ p, |pin p| ≤ B)
    (hbudget : energy pin + Fintype.card (ExtendedVar V C) = B ^ 2)
    (Z : Matrix U W (Rq q d))
    (steps : List (RowShearStep (Rq q d) (CoreRow (ExtendedVar V C) C P ⊕ U)))
    (pi : Equiv.Perm (FullColumn (ExtendedVar V C) P (U ⊕ W)))
    (signs : FullColumn (ExtendedVar V C) P (U ⊕ W) → Bool)
    (z : FullColumn (ExtendedVar V C) P (U ⊕ W) → Fin d → Int)
    (hz : EncodedShortRelation hd B (mixedMatrix steps pi signs (unmixedMatrix clauses Z))
      (applyRowShears steps (unmixedTarget pin)) z) :
    ∀ c, (clauses c).eval
      (extract (vectorAnswer (signedUnpermute pi signs z)) (coefficientZero hd)) = true := by
  have h := (mixed_relation_iff hd clauses pin B Z steps pi signs z).mp hz
  exact every_answer_extracts clauses pin (coefficientZero hd) q B hB hq hq4 hpin hbudget
    (vectorAnswer (signedUnpermute pi signs z)) h.1

/-- Complete forward witness for the generated core, diagonal padding, and all
public row/column mixing, with the same full coefficient norm bound. -/
theorem forward_mixed_relation {V C P U W : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq C] [DecidableEq P] [DecidableEq U]
    (hd : 0 < d) (clauses : C → Clause V) (pin : P → Int) (B : Int)
    (Z : Matrix U W (Rq q d))
    (steps : List (RowShearStep (Rq q d) (CoreRow (ExtendedVar V C) C P ⊕ U)))
    (pi : Equiv.Perm (FullColumn (ExtendedVar V C) P (U ⊕ W)))
    (signs : FullColumn (ExtendedVar V C) P (U ⊕ W) → Bool)
    (x : V → Bool) (hx : ∀ c, (clauses c).eval x = true)
    (hbudget : energy pin + Fintype.card (ExtendedVar V C) = B ^ 2) :
    EncodedShortRelation hd B (mixedMatrix steps pi signs (unmixedMatrix clauses Z))
      (applyRowShears steps (unmixedTarget pin))
      (signedPermute pi signs (answerVector (forward clauses pin (coefficientZero hd) x))) := by
  apply mixed_encoded_forward
  exact forward_unmixed_relation hd clauses pin B Z x hx hbudget

/-- Forward then inverse public mixing recovers the exact original input bits. -/
theorem extract_mixed_forward {V C P U W : Type*}
    (hd : 0 < d) (clauses : C → Clause V) (pin : P → Int)
    (pi : Equiv.Perm (FullColumn (ExtendedVar V C) P (U ⊕ W)))
    (signs : FullColumn (ExtendedVar V C) P (U ⊕ W) → Bool) (x : V → Bool) :
    extract (vectorAnswer (signedUnpermute pi signs
      (signedPermute pi signs (answerVector (forward clauses pin (coefficientZero hd) x)))))
      (coefficientZero hd) = x := by
  rw [signedUnpermute_signedPermute, vectorAnswer_answerVector, extract_forward]

end Quotient

theorem core_row_count {V C P : Type*} [Fintype V] [Fintype C] [Fintype P] :
    Fintype.card (CoreRow (ExtendedVar V C) C P) =
      Fintype.card (ExtendedVar V C) + Fintype.card C + Fintype.card P := by
  simp [CoreRow, add_assoc, add_comm, add_left_comm]

theorem core_column_count {V C P : Type*} [Fintype V] [Fintype C] [Fintype P] :
    Fintype.card (CoreColumn (ExtendedVar V C) P) =
      2 * Fintype.card (ExtendedVar V C) + Fintype.card P := by
  simp [CoreColumn]
  omega

theorem extended_variable_count {V C : Type*} [Fintype V] [Fintype C] :
    Fintype.card (ExtendedVar V C) = Fintype.card V + 2 * Fintype.card C := by
  simp [ExtendedVar, mul_comm]

theorem full_column_count {V P U W : Type*}
    [Fintype V] [Fintype P] [Fintype U] [Fintype W] :
    Fintype.card (FullColumn V P (U ⊕ W)) =
      2 * Fintype.card V + Fintype.card P + Fintype.card U + Fintype.card W := by
  simp [FullColumn, CoreColumn]
  omega

end NuSeal.CompilerMatrix
