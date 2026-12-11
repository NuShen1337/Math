import Theoretical.Source.SourceCircuit

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# A common source-verifier graph and its original scalar compiler

The capacity depends only on public dimensions and the source magnitude width.
The actual source checker is converted to a typed NAND code and padded to that
capacity. Its matrix and threshold enter only through serialized descriptor
bits. Two constant inputs are shared with the evaluator's explicit public pins,
so extraction returns exactly the original raw source word.
-/
set_option maxHeartbeats 2000000

namespace NuSeal.SourceCircuitCompiler
open Compiler NandArithmetic UniversalNand SourceCircuit SourceEncoding

/-- Transport only the public number of gate slots. -/
def castCode {n t u : Nat} (h : t = u) (c : Code n t) : Code n u := h ▸ c

@[simp] theorem castCode_eval {n t u : Nat} (h : t = u) (c : Code n t)
    (x : Fin n → Bool) : (castCode h c).eval x = c.eval x := by
  cases h
  rfl

/-- Computable serialization input at the common public capacity. -/
def code {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int) :
    Code (SourceCircuit.inputs r d B) (sourcePad r d t B) :=
  let c := circuit (d := d) B F S
  castCode (Nat.add_sub_of_le (circuit_gates_le (d := d) B F S))
    ((Code.ofProgram c.program (c.output 0)).pad (sourcePad r d t B - c.gates))

@[simp] theorem code_eval {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (x : Fin (SourceCircuit.inputs r d B) → Bool) :
    (code (d := d) B F S).eval x = (circuit (d := d) B F S).eval x 0 := by
  simp only [code, castCode_eval, Code.pad_eval, Code.ofProgram_eval]
  rfl

abbrev descriptionLength (r d t B : Nat) : Nat :=
  descriptionBits (SourceCircuit.inputs r d B) (sourcePad r d t B)

/-- Explicit descriptor data, with no correctness assumption embedded in it. -/
def description {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int) :
    Fin (descriptionLength r d t B) → Bool := (code (d := d) B F S).serialize.bits

/-- Identify the source checker's constants with the evaluator's public pins. -/
def sharedConstants {s a : Nat} : Fin (s + ((a + 2) + 2)) → Fin (s + (a + 2)) :=
  Fin.addCases descriptorSlot
    (Fin.addCases (fun i => i.natAdd s) (fun i => (i.natAdd a).natAdd s))

/-- Every original raw bit remains secret; both copies of each constant agree. -/
theorem evaluatorInputs_sharedConstants {s a : Nat} (desc : Fin s → Bool)
    (x : Fin a → Bool) :
    evaluatorInputs desc x ∘ sharedConstants =
      evaluatorInputs desc (Fin.append x (fun i : Fin 2 => i.val == 1)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [sharedConstants, evaluatorInputs, descriptorSlot]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [sharedConstants, evaluatorInputs]
    · simp [sharedConstants, evaluatorInputs]

/-- A single circuit for all binary matrices and thresholds of this public size. -/
def commonCircuit (r d t B : Nat) : Circuit
    (descriptionLength r d t B + (SourceEncoding.bitLength r d B + 2)) 1 :=
  (universalCircuit (SourceCircuit.inputs r d B) (sourcePad r d t B)).relabel sharedConstants

/-- Only public parameters determine the NAND graph and designated output. -/
def commonGraph (r d t B : Nat) : EvaluatorGraph (descriptionLength r d t B)
    (SourceEncoding.bitLength r d B) (commonCircuit r d t B).wires :=
  ⟨(commonCircuit r d t B).program, (commonCircuit r d t B).output 0⟩

/-- The original pinned compiler instance for this concrete source description. -/
abbrev compiledSource {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int) :=
  (commonGraph r d t B).pinned (description (d := d) B F S)

section
-- Keep the parameterized graph opaque during these two projection proofs.
-- Explicit rewrites below still expose its circuit semantics when needed.
attribute [local irreducible] commonCircuit

/-- Exact source semantics on all raw strings, including noncanonical strings. -/
theorem commonGraph_eval {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (commonGraph r d t B).eval (description (d := d) B F S) x =
      sourceVerifier B F S (SourceCircuitSemantics.toBinaryWord x) := by
  change (commonCircuit r d t B).eval (evaluatorInputs (description B F S) x) 0 = _
  rw [commonCircuit, Circuit.eval_relabel, evaluatorInputs_sharedConstants]
  rw [universalCircuit_eval]
  simp only [description, Descriptor.ofBits_bits, Code.serialize_eval, code_eval]
  exact circuit_eval B F S hS x

/-- The selected matrix and threshold affect only descriptor unit clauses. -/
theorem common_topology {r d t : Nat} (B F F' : Nat)
    (S S' : Fin t → Fin r → Int) :
    ((commonGraph r d t B).pinned (description (d := d) B F S)).program =
      ((commonGraph r d t B).pinned (description (d := d) B F' S')).program ∧
    ((commonGraph r d t B).pinned (description (d := d) B F S)).output =
      ((commonGraph r d t B).pinned (description (d := d) B F' S')).output := by
  exact ⟨Eq.refl (commonGraph r d t B).program, Eq.refl (commonGraph r d t B).output⟩

end

/-- Generated modulus, radius, and compiler dimensions are equally independent. -/
theorem parameters_independent {r d t : Nat} (B F F' : Nat)
    (S S' : Fin t → Fin r → Int) (N : Nat) :
    ((commonGraph r d t B).pinned (description (d := d) B F S)).compilerParameters N =
      ((commonGraph r d t B).pinned (description (d := d) B F' S')).compilerParameters N :=
  (commonGraph r d t B).parameters_code_independent _ _ N

/-- The relabeling does not introduce or duplicate a NAND gate. -/
theorem commonCircuit_gates (r d t B : Nat) :
    (commonCircuit r d t B).gates =
      (universalCircuit (SourceCircuit.inputs r d B) (sourcePad r d t B)).gates := by
  simp [commonCircuit]

/-- Explicit polynomial gate bound for the actual common source graph. -/
theorem commonGraph_gates_le (r d t B : Nat) :
    (commonGraph r d t B).program.gates ≤
      sourcePad r d t B * (6 * (SourceCircuit.inputs r d B + sourcePad r d t B)^2 +
        16 * (SourceCircuit.inputs r d B + sourcePad r d t B) + 5) +
      (3 * (SourceCircuit.inputs r d B + sourcePad r d t B)^2 +
        8 * (SourceCircuit.inputs r d B + sourcePad r d t B) + 4) := by
  change (commonCircuit r d t B).gates ≤ _
  rw [commonCircuit_gates]
  exact universalCircuit_gates _ _

/-- The source descriptor has a polynomial, public, matrix-independent length. -/
theorem descriptionLength_polynomial (r d t B : Nat) :
    descriptionLength r d t B =
      (2 * sourcePad r d t B + 1) * (SourceCircuit.inputs r d B + sourcePad r d t B) :=
  descriptionBits_polynomial _ _

/-- Every accepting original raw word has a full scalar compiler witness. -/
theorem scalarFwd_complete {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (N : Nat) (bits : List Bool)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool)
    (hx : sourceVerifier B F S (SourceCircuitSemantics.toBinaryWord x) = true) :
    ((commonGraph r d t B).pinned (description B F S)).RawScalarComp N bits
      ((commonGraph r d t B).ScalarFwd (description B F S) N bits x) := by
  apply EvaluatorGraph.ScalarFwd_complete
  rw [commonGraph_eval B F S hS]
  exact hx

/-- Arbitrary valid scalar answers extract an accepting original raw word. -/
theorem scalar_every_answer_Ext {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (N : Nat) (bits : List Bool)
    (v : ((commonGraph r d t B).pinned (description B F S)).ScalarAnswer N)
    (hv : ((commonGraph r d t B).pinned (description B F S)).RawScalarComp N bits v) :
    sourceVerifier B F S (SourceCircuitSemantics.toBinaryWord
      ((commonGraph r d t B).ScalarExt (description B F S) N bits v)) = true := by
  rw [← commonGraph_eval B F S hS]
  exact (commonGraph r d t B).scalar_every_answer_Ext _ N bits v hv

/-- Forward compilation followed by extraction recovers every source bit. -/
theorem scalarExt_scalarFwd {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (N : Nat) (bits : List Bool) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (commonGraph r d t B).ScalarExt (description B F S) N bits
      ((commonGraph r d t B).ScalarFwd (description B F S) N bits x) = x :=
  (commonGraph r d t B).ScalarExt_ScalarFwd _ N bits x

/-- Search existence is exactly the original fixed-width source acceptance. -/
theorem scalar_comp_iff_source_accepts {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (N : Nat) (bits : List Bool) :
    (∃ v : ((commonGraph r d t B).pinned (description B F S)).ScalarAnswer N,
      ((commonGraph r d t B).pinned (description B F S)).RawScalarComp N bits v) ↔
    ∃ x : Fin (SourceEncoding.bitLength r d B) → Bool,
      sourceVerifier B F S (SourceCircuitSemantics.toBinaryWord x) = true := by
  rw [(commonGraph r d t B).scalar_comp_iff_accepts]
  simp only [commonGraph_eval B F S hS]

/-- The common graph's CNF retains every gate and every public unit pin. -/
theorem common_clause_bound {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int) :
    (compiledSource (d := d) B F S).clauses.length ≤
      3 * (sourcePad r d t B *
        (6 * (SourceCircuit.inputs r d B + sourcePad r d t B)^2 +
          16 * (SourceCircuit.inputs r d B + sourcePad r d t B) + 5) +
        (3 * (SourceCircuit.inputs r d B + sourcePad r d t B)^2 +
          8 * (SourceCircuit.inputs r d B + sourcePad r d t B) + 4)) +
      (2 * sourcePad r d t B + 1) * (SourceCircuit.inputs r d B + sourcePad r d t B) + 3 := by
  rw [EvaluatorGraph.common_clause_count]
  have hd := descriptionLength_polynomial r d t B
  have h := commonGraph_gates_le r d t B
  omega

/-- Refinement with the exact original ZMod 2 source-word domain. -/
theorem commonGraph_eval_binaryWord {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (u : BinaryWord (SourceEncoding.bitLength r d B)) :
    (commonGraph r d t B).eval (description (d := d) B F S) (fun i => bitToBool (u i)) =
      sourceVerifier B F S u := by
  simpa only [SourceCircuitSemantics.toBinaryWord_bitToBool] using
    commonGraph_eval B F S hS (fun i => bitToBool (u i))

/-- No valid scalar answer can extract a false source coefficient witness. -/
theorem scalar_every_answer_source_relation {r d t : Nat} (B F : Nat)
    (S : Fin t → Fin r → Int) (hS : BinaryMatrix S) (N : Nat) (bits : List Bool)
    (v : (compiledSource (d := d) B F S).ScalarAnswer N)
    (hv : (compiledSource (d := d) B F S).RawScalarComp N bits v) :
    RingEncoding.CoefficientCoreRelation B F S
      (decode B (SourceCircuitSemantics.toBinaryWord
        ((commonGraph r d t B).ScalarExt (description B F S) N bits v))) :=
  sourceVerifier_sound B F S _ (scalar_every_answer_Ext B F S hS N bits v hv)

/-- End-to-end existence for the original integer coefficients and exact norm. -/
theorem scalar_comp_iff_source_relation {r d t : Nat} (B F : Nat)
    (S : Fin t → Fin r → Int) (hS : BinaryMatrix S) (N : Nat) (bits : List Bool) :
    (∃ v : (compiledSource (d := d) B F S).ScalarAnswer N,
      (compiledSource (d := d) B F S).RawScalarComp N bits v) ↔
    ∃ y : Fin r → Fin d → Int, RingEncoding.CoefficientCoreRelation B F S y := by
  rw [scalar_comp_iff_source_accepts B F S hS]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨decode B (SourceCircuitSemantics.toBinaryWord x), sourceVerifier_sound B F S _ hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨fun i => bitToBool (encode B y i), ?_⟩
    simpa only [SourceCircuitSemantics.toBinaryWord_bitToBool] using
      sourceVerifier_complete B F S y hy

end NuSeal.SourceCircuitCompiler
