import Theoretical.Source.SourceProgramSerializationSourceMachine
import Theoretical.Source.SourceProgramSerializationPoint

/-!
# One ordinary-bit NAND generator for both original source-program branches

The public dimensions fix a single graph. Its input consists of the branch tag,
the complete compact source record, and an unrestricted point word. Both branch
DAGs execute exactly once; a final NAND multiplexer selects each descriptor bit.
The point branch obtains both constants from the tag input, including at width
zero. No branch target or source entry affects the generator's topology.
-/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand SourceEncoding
open scoped BigOperators

/-- Tag, complete binary-menu source record, and raw point word. -/
def programDataLength (r t n : Nat) : Nat :=
  1 + (compactSourceDataLength r t n + n)

def programTagSlot (r t n : Nat) : Fin (programDataLength r t n) :=
  (0 : Fin 1).castAdd (compactSourceDataLength r t n + n)

def programSourceSlot (r t n : Nat) (i : Fin (compactSourceDataLength r t n)) :
    Fin (programDataLength r t n) := (i.castAdd n).natAdd 1

def programPointSlot (r t n : Nat) (i : Fin n) :
    Fin (programDataLength r t n) := (i.natAdd (compactSourceDataLength r t n)).natAdd 1

/-- Canonical ordinary-bit encoding, with zeroes in the unused branch block. -/
def programBits {r t n : Nat} :
    SourceProgram (SourcePaddingCircuit.Instance r t) n → Fin (programDataLength r t n) → Bool
  | .source a h eta => Fin.append (fun _ : Fin 1 => false)
      (Fin.append (compactSourceDataBits a h eta) (fun _ : Fin n => false))
  | .point p => Fin.append (fun _ : Fin 1 => true)
      (Fin.append (fun _ : Fin (compactSourceDataLength r t n) => false)
        (fun i => bitToBool (p i)))

@[simp] theorem programBits_source_tag {r t n : Nat}
    (a : SourcePaddingCircuit.Instance r t) (h : IsolationOutcome n) (eta : BinaryWord n) :
    programBits (.source a h eta) (programTagSlot r t n) = false := by
  simp only [programBits, programTagSlot, Fin.append_left]

@[simp] theorem programBits_point_tag {r t n : Nat} (p : BinaryWord n) :
    programBits (.point p : SourceProgram (SourcePaddingCircuit.Instance r t) n)
      (programTagSlot r t n) = true := by
  simp only [programBits, programTagSlot, Fin.append_left]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem programBits_source_record {r t n : Nat}
    (a : SourcePaddingCircuit.Instance r t) (h : IsolationOutcome n) (eta : BinaryWord n) :
    programBits (.source a h eta) ∘ programSourceSlot r t n = compactSourceDataBits a h eta := by
  funext i
  simp only [programBits, programSourceSlot, Function.comp_apply, Fin.append_right, Fin.append_left]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem programBits_point_word {r t n : Nat} (p : BinaryWord n) :
    programBits (.point p : SourceProgram (SourcePaddingCircuit.Instance r t) n) ∘
      programPointSlot r t n = fun i => bitToBool (p i) := by
  funext i
  simp only [programBits, programPointSlot, Function.comp_apply, Fin.append_right]

/-- A fixed selector layer over two already-computed descriptor bundles. -/
def programMux (n : Nat) : Circuit (1 + (n+n)) n :=
  Circuit.bundle (fun i => Circuit.mux.relabel (fun k : Fin 3 =>
    if k = 0 then (0 : Fin 1).castAdd (n+n)
    else if k = 1 then (i.natAdd n).natAdd 1
    else (i.castAdd n).natAdd 1))

@[simp] theorem programMux_eval (n : Nat) (tag : Bool) (source point : Fin n → Bool) :
    (programMux n).eval (Fin.append (fun _ : Fin 1 => tag) (Fin.append source point)) =
      fun i => if tag then point i else source i := by
  funext i
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [programMux, Circuit.eval_bundle, Circuit.eval_relabel, Circuit.eval_mux,
    Function.comp_apply, h10, h20, h21, ↓reduceIte, Fin.append_left, Fin.append_right]

@[simp] theorem programMux_gates (n : Nat) : (programMux n).gates = 8*n := by
  simp only [programMux, Circuit.gates_bundle, Circuit.gates_relabel, Circuit.gates_mux,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

/-- Point serialization with internal constants synthesized from the branch tag. -/
def programPointGenerator (r d t B : Nat) :
    Circuit (programDataLength r t (SourceEncoding.bitLength r d B))
      (SourcePaddingCircuit.descriptorLength r d t B) :=
  ((Circuit.select (programPointSlot r t (SourceEncoding.bitLength r d B))).fanout
    (KESelectorCircuit.constants (programTagSlot r t (SourceEncoding.bitLength r d B)))).comp
      (pointPinnedGenerator (SourceEncoding.bitLength r d B) (SourcePaddingCircuit.capacity r d t B))

theorem programPointGenerator_eval (r d t B : Nat)
    (x : Fin (programDataLength r t (SourceEncoding.bitLength r d B)) → Bool) :
    (programPointGenerator r d t B).eval x =
      (pointDescriptor (SourceEncoding.bitLength r d B) (SourcePaddingCircuit.capacity r d t B)
        (x ∘ programPointSlot r t (SourceEncoding.bitLength r d B))).bits := by
  simp only [programPointGenerator, Circuit.eval_comp, Circuit.eval_fanout,
    Circuit.eval_select, KESelectorCircuit.constants_eval]
  exact pointPinnedGenerator_eval _ _ _

@[simp] theorem programPointGenerator_gates (r d t B : Nat) :
    (programPointGenerator r d t B).gates =
      3 + (pointPinnedGenerator (SourceEncoding.bitLength r d B)
        (SourcePaddingCircuit.capacity r d t B)).gates := by
  simp only [programPointGenerator, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_select, KESelectorCircuit.constants_gates, Nat.zero_add]

/-- One fixed public-dimension graph shares both branch computations before
multiplexing their outputs. The tag is ordinary input data, not a topology choice. -/
def programGenerator (r d t B F : Nat) :
    Circuit (programDataLength r t (SourceEncoding.bitLength r d B))
      (SourcePaddingCircuit.descriptorLength r d t B) :=
  ((Circuit.select (fun _ : Fin 1 => programTagSlot r t (SourceEncoding.bitLength r d B))).fanout
    (((compactSourceGenerator r d t B F).relabel
      (programSourceSlot r t (SourceEncoding.bitLength r d B))).fanout
        (programPointGenerator r d t B))).comp
          (programMux (SourcePaddingCircuit.descriptorLength r d t B))

/-- Branch selection is computed by real NAND gates, even on arbitrary input words. -/
theorem programGenerator_eval (r d t B F : Nat)
    (x : Fin (programDataLength r t (SourceEncoding.bitLength r d B)) → Bool) :
    (programGenerator r d t B F).eval x = fun i =>
      if x (programTagSlot r t (SourceEncoding.bitLength r d B)) then
        (programPointGenerator r d t B).eval x i
      else (compactSourceGenerator r d t B F).eval
        (x ∘ programSourceSlot r t (SourceEncoding.bitLength r d B)) i := by
  simp only [programGenerator, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Circuit.eval_relabel, Function.comp_def, programMux_eval]

/-- Literal descriptor equality for every original branch, including every point
word and the empty point word, at their common original public capacity. -/
theorem programGenerator_description {r d t : Nat} (B F : Nat)
    (p : SourceProgram (SourcePaddingCircuit.Instance r t) (SourceEncoding.bitLength r d B)) :
    (programGenerator r d t B F).eval (programBits p) =
      SourcePaddingCircuit.description B F p := by
  cases p with
  | source a h eta =>
    simp only [programGenerator_eval, programBits_source_tag, Bool.false_eq_true,
      ↓reduceIte, programBits_source_record]
    exact compactSourceGenerator_description B F a h eta
  | point p =>
    simp only [programGenerator_eval, programBits_point_tag, ↓reduceIte]
    rw [show (fun i => (programPointGenerator r d t B).eval (programBits (.point p)) i) =
        (programPointGenerator r d t B).eval (programBits (.point p)) from rfl,
      programPointGenerator_eval, programBits_point_word,
      pointDescriptor_eq_code (t := t) B F]
    simp only [boolToBit_bitToBool]
    rfl

/-- Exact cost exposes the two shared branch DAGs and the final selector layer. -/
@[simp] theorem programGenerator_gates (r d t B F : Nat) :
    (programGenerator r d t B F).gates =
      (compactSourceGenerator r d t B F).gates +
        (3 + (pointPinnedGenerator (SourceEncoding.bitLength r d B)
          (SourcePaddingCircuit.capacity r d t B)).gates) +
        8*SourcePaddingCircuit.descriptorLength r d t B := by
  simp only [programGenerator, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_select, Circuit.gates_relabel, programPointGenerator_gates,
    programMux_gates, Nat.zero_add]

/-- There is no multiplicative replication of either branch at output selection. -/
theorem programGenerator_gates_le (r d t B F : Nat) :
    (programGenerator r d t B F).gates ≤
      (compactSourceGenerator r d t B F).gates + 3 +
        SourcePaddingCircuit.descriptorLength r d t B *
          pointSelectorBound (SourceEncoding.bitLength r d B) +
        8*SourcePaddingCircuit.descriptorLength r d t B := by
  rw [programGenerator_gates]
  have h := pointPinnedGenerator_gates_le (SourceEncoding.bitLength r d B)
    (SourcePaddingCircuit.capacity r d t B)
  change _ ≤ (compactSourceGenerator r d t B F).gates + 3 +
    descriptionBits (SourceEncoding.bitLength r d B+2) (SourcePaddingCircuit.capacity r d t B) *
      pointSelectorBound (SourceEncoding.bitLength r d B) + _
  omega

/-- Direct specialization to the literal original-N compiler's descriptor. -/
theorem programGenerator_originalDescription (N : Nat) (hN : 16 ≤ N)
    (p : SourceProgram (SourcePaddingCircuit.originalInstance N)
      (SourcePaddingCircuit.originalLength N hN)) :
    (programGenerator (N^2) 256 (N^2) (generatedSourceParameters N hN).radius
      (generatedSourceParameters N hN).scale).eval (programBits p) =
      SourcePaddingCircuit.originalDescription N hN p :=
  programGenerator_description (generatedSourceParameters N hN).radius
    (generatedSourceParameters N hN).scale p

end NuSeal.SourceProgramSerialization
