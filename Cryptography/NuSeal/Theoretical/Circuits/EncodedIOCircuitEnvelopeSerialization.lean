import Theoretical.Circuits.EncodedIOCircuitEnvelope
import Theoretical.Source.EncodedSourceIOPinsVectorSerialization

/-!
# Exact ordinary-bit serialization into a fixed native circuit envelope

An actual NAND preprocessor shifts gate addresses when the public input budget
grows and applies the existing output-tied dead-gate padding convention. The
source descriptor enters as ordinary data. Public dimensions determine the
finite topology; no inverse decoder or serialization oracle is assumed.
-/
namespace NuSeal.EncodedIOCircuitEnvelope
open NandArithmetic UniversalNand SourceProgramSerialization
open scoped BigOperators

/-- A real input coordinate supplies the seed used to synthesize constants. -/
def descriptorSeed {n : Nat} (seed : Fin n) (t : Nat) : Fin (descriptionBits n t) :=
  outputSlot (seed.castAdd t)

/-- Relabel the dynamically read syntax record by the public input embedding. -/
def embeddedRecordExpr {n targetN : Nat} (hN : n ≤ targetN) (t : Nat) :
    RecordExpr (descriptionBits n t+2) targetN 1 t :=
  relabelExpr (EncodedSourceIOPins.descriptorRecordExpr n t) (Fin.castLE hN)

theorem embeddedRecordExpr_eval {n t targetN : Nat} (hN : n ≤ targetN) (code : Code n t) :
    (embeddedRecordExpr hN t).eval (KESelectorCircuit.pinned code.serialize.bits) =
      encodeCircuit (embeddedCircuit hN code) t := by
  rw [embeddedRecordExpr, relabelExpr_eval, EncodedSourceIOPins.descriptorRecordExpr_eval,
    relabelRecord_encode _ _ (by simp)]
  rfl

theorem embeddedRecordExpr_bounded {n targetN : Nat} (hN : n ≤ targetN) (t : Nat) :
    (embeddedRecordExpr hN t).Bounded ((n+t)*5) := by
  simpa only [Nat.zero_add, embeddedRecordExpr] using relabelExpr_bounded
    (EncodedSourceIOPins.descriptorRecordExpr n t)
    (EncodedSourceIOPins.descriptorRecordExpr_bounded n t) (Fin.castLE hN)

/-- Total NAND translation of ordinary descriptor bits to the public envelope. -/
def generator {n targetN : Nat} (seed : Fin n) (hN : n ≤ targetN) (t targetT : Nat) :
    Circuit (descriptionBits n t) (descriptionBits targetN targetT) :=
  ((embeddedRecordExpr hN t).compile (descriptorSeed seed t)).comp
    (paddingGenerator targetN t targetT)

/-- Exact graph serialization, including the address shifts and padding edges. -/
theorem generator_eval {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : t ≤ targetT) (code : Code n t) :
    (generator seed hN t targetT).eval code.serialize.bits =
      (embedCode hN hT code).serialize.bits := by
  rw [generator, Circuit.eval_comp, RecordExpr.compile_eval, embeddedRecordExpr_eval]
  simpa only [embedCode] using paddingGenerator_encode (embeddedCircuit hN code) t targetT
    (by simp) (by simpa using hT)

/-- A numerical polynomial in the two source and two target public dimensions. -/
def generatorGateBound (n t targetN targetT : Nat) : Nat :=
  6 + (t+1+(2*t+1)*(targetN+t))*((n+t)*5) +
    (2*targetT+1)*(targetN+targetT)*(5*t+10)

theorem generator_gates_le {n targetN : Nat} (seed : Fin n) (hN : n ≤ targetN)
    (t targetT : Nat) :
    (generator seed hN t targetT).gates ≤ generatorGateBound n t targetN targetT := by
  rw [generator, Circuit.gates_comp]
  calc
    _ ≤ (3+recordLength targetN 1 t*((n+t)*5)) +
        (3+(2*targetT+1)*(targetN+targetT)*(5*t+10)) :=
      Nat.add_le_add
        (RecordExpr.compile_gates_le _ _ _ (embeddedRecordExpr_bounded hN t))
        (paddingGenerator_gates_le_polynomial targetN t targetT)
    _ = generatorGateBound n t targetN targetT := by
      unfold generatorGateBound recordLength
      ring

/-- The same input-block/output-block order is retained for every code. -/
def vectorGenerator {n targetN : Nat} (seed : Fin n) (hN : n ≤ targetN)
    (t targetT count : Nat) :
    Circuit (count*descriptionBits n t) (count*descriptionBits targetN targetT) :=
  Circuit.bundle (fun i =>
    ((generator seed hN t targetT).relabel
      (fun j => finProdFinEquiv ((finProdFinEquiv.symm i).1,j))).mapOutput
      (fun _ => (finProdFinEquiv.symm i).2))

/-- Exact complete-vector serialization; specializing count to three gives the
fixed output-first native descriptor layout without changing any coordinate. -/
theorem vectorGenerator_eval {n t targetN targetT count : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : t ≤ targetT) (cs : Fin count → Code n t) :
    (vectorGenerator seed hN t targetT count).eval (EncodedSourceIOPins.codeVectorBits cs) =
      EncodedSourceIOPins.codeVectorBits (fun i => embedCode hN hT (cs i)) := by
  funext i
  simp only [vectorGenerator, Circuit.eval_bundle, Circuit.eval_mapOutput,
    Circuit.eval_relabel, Function.comp_apply]
  have hread : EncodedSourceIOPins.codeVectorBits cs ∘
      (fun j => finProdFinEquiv ((finProdFinEquiv.symm i).1,j)) =
        (cs (finProdFinEquiv.symm i).1).serialize.bits := by
    funext j
    exact EncodedSourceIOPins.codeVectorBits_slot cs _ j
  rw [hread, generator_eval seed hN hT]
  rfl

theorem vectorGenerator_gates {n targetN : Nat} (seed : Fin n) (hN : n ≤ targetN)
    (t targetT count : Nat) :
    (vectorGenerator seed hN t targetT count).gates =
      count*descriptionBits targetN targetT*(generator seed hN t targetT).gates := by
  simp [vectorGenerator]

def vectorGeneratorGateBound (n t targetN targetT count : Nat) : Nat :=
  count*descriptionBits targetN targetT*generatorGateBound n t targetN targetT

theorem vectorGenerator_gates_le {n targetN : Nat} (seed : Fin n) (hN : n ≤ targetN)
    (t targetT count : Nat) :
    (vectorGenerator seed hN t targetT count).gates ≤
      vectorGeneratorGateBound n t targetN targetT count := by
  rw [vectorGenerator_gates]
  exact Nat.mul_le_mul_left _ (generator_gates_le seed hN t targetT)

#print axioms descriptorSeed
#print axioms embeddedRecordExpr
#print axioms embeddedRecordExpr_eval
#print axioms embeddedRecordExpr_bounded
#print axioms generator
#print axioms generator_eval
#print axioms generatorGateBound
#print axioms generator_gates_le
#print axioms vectorGenerator
#print axioms vectorGenerator_eval
#print axioms vectorGenerator_gates
#print axioms vectorGeneratorGateBound
#print axioms vectorGenerator_gates_le

end NuSeal.EncodedIOCircuitEnvelope
