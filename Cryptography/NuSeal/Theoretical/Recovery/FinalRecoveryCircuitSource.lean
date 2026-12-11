import Theoretical.Source.SourceCircuitCompiler
import Theoretical.Source.SourcePaddingCircuitOriginal

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Descriptor-independent checking of decoded final source answers

The last check is not the canonical source-word checker: negative-zero raw
representations must have exactly the same result as their decoded integers.
Only the actual rows and squared-norm circuits are used. Their serialized code
is ordinary input to a common universal NAND graph of dimension-only capacity.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.FinalRecoveryCircuit
open Compiler NandArithmetic SourceEncoding SourceCircuitSemantics UniversalNand

/-- Exact integer rows and norm, deliberately with no raw-word canonicality test. -/
def decodedCircuit {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int) :
    Circuit (SourceCircuit.inputs r d B) 1 :=
  ((SourceCircuit.rowsCircuit B S).fanout (SourceCircuit.normCircuit B F)).comp Circuit.and

theorem decodedCircuit_core {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (decodedCircuit (d := d) B F S).eval (SourceCircuit.rawInputs x) 0 = true ↔
      RingEncoding.CoefficientCoreRelation B F S (decode B (toBinaryWord x)) := by
  rw [decodedCircuit, Circuit.eval_andPair, Bool.and_eq_true,
    SourceCircuit.rowsCircuit_eval, SourceCircuit.normCircuit_eval]
  unfold RingEncoding.CoefficientCoreRelation
  simp only [row_eq_iff_split S hS x]
  rw [decoded_norm, ← norm_le_threshold_iff, ← normSqNat_cast, ← thresholdNat_cast,
    Nat.cast_le]

theorem decodedCircuit_gates_le {r d t : Nat} (B F : Nat)
    (S : Fin t → Fin r → Int) :
    (decodedCircuit (d := d) B F S).gates ≤ SourceCircuit.sourcePad r d t B := by
  simp only [decodedCircuit, Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_and]
  have hr := SourceCircuit.rowsCircuit_gates_le (d := d) B S
  have hn := SourceCircuit.normCircuit_gates_le r d B F
  unfold SourceCircuit.sourcePad
  omega

/-- Real NAND code for the final check, padded to the same public capacity. -/
def decodedCode {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int) :
    Code (SourceCircuit.inputs r d B) (SourceCircuit.sourcePad r d t B) :=
  let c := decodedCircuit (d := d) B F S
  SourceCircuitCompiler.castCode (Nat.add_sub_of_le (decodedCircuit_gates_le (d := d) B F S))
    ((Code.ofProgram c.program (c.output 0)).pad (SourceCircuit.sourcePad r d t B - c.gates))

@[simp] theorem decodedCode_eval {r d t : Nat} (B F : Nat)
    (S : Fin t → Fin r → Int) (x : Fin (SourceCircuit.inputs r d B) → Bool) :
    (decodedCode (d := d) B F S).eval x = (decodedCircuit (d := d) B F S).eval x 0 := by
  simp only [decodedCode, SourceCircuitCompiler.castCode_eval, Code.pad_eval, Code.ofProgram_eval]
  rfl

abbrev sourceDescriptionLength (r d t B : Nat) :=
  SourceCircuitCompiler.descriptionLength r d t B

def sourceDescription {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int) :
    Fin (sourceDescriptionLength r d t B) → Bool := (decodedCode (d := d) B F S).serialize.bits

/-- One graph fixed before either the source matrix or threshold is supplied. -/
abbrev sourceCircuit (r d t B : Nat) := SourceCircuitCompiler.commonCircuit r d t B

section
attribute [local irreducible] SourceCircuitCompiler.commonCircuit

theorem sourceCircuit_core {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (sourceCircuit r d t B).eval (evaluatorInputs (sourceDescription (d := d) B F S) x) 0 = true ↔
      RingEncoding.CoefficientCoreRelation B F S (decode B (toBinaryWord x)) := by
  rw [sourceCircuit, SourceCircuitCompiler.commonCircuit, Circuit.eval_relabel,
    SourceCircuitCompiler.evaluatorInputs_sharedConstants, universalCircuit_eval]
  simp only [sourceDescription, Descriptor.ofBits_bits, Code.serialize_eval, decodedCode_eval]
  exact decodedCircuit_core B F S hS x

/-- All raw words, not merely valid compiled witnesses, agree with the original
modular-and-norm final check at the original generated parameters. -/
theorem sourceCircuit_finalSourceCheck (N : Nat) (hN : 16 ≤ N) {t z : Nat}
    (S : Fin t → Fin (N ^ 2) → Int) (hS : BinaryMatrix S)
    (x : Fin (SourcePaddingCircuit.originalLength N hN) → Bool) :
    (sourceCircuit (N ^ 2) 256 t (generatedSourceParameters N hN).radius).eval
      (evaluatorInputs (sourceDescription (d := 256) (generatedSourceParameters N hN).radius
        (generatedSourceParameters N hN).scale S) x) 0 =
      finalSourceCheck (z := z) (generatedSourceParameters N hN) S
        (decode (generatedSourceParameters N hN).radius (toBinaryWord x)) := by
  apply Bool.eq_iff_iff.mpr
  rw [sourceCircuit_core _ _ S hS x]
  exact ⟨finalSourceCheck_complete _ _ _, fun hc =>
    generated_finalSourceCheck_sound N hN S _ (by omega) hS hc⟩

end
end NuSeal.FinalRecoveryCircuit
