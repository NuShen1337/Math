import Theoretical.Transfer.Encoded.EncodedCommonOracleBackend
import Theoretical.Transfer.Quantum.QuantumOracleBackendFairBits
import Theoretical.Circuits.QuantumOracleBackendFlatDAG

/-!
# Actual finite quantum primitives for the encoded common-oracle backend

The fresh decoder is supplied as a concrete finite gate program. Its raw Boolean
kernel is derived from that program's Born law. The other three operations use
actual Hadamard/measurement programs with exact fair-bit laws. The adapter is
pointwise on every classical bit word, including malformed encodings; no law
realizability assumption or input canonicalization is used.
-/
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG EncodedCommonOracle FiniteRealLaw

/-- Actual programs for the disjoint union of two finite operation alphabets. -/
def sumImplementation {σ τ : Signature} (left : Implementation σ) (right : Implementation τ) :
    Implementation (sumSignature σ τ)
  | .inl op => left op
  | .inr op => right op

theorem semantics_sumImplementation {σ τ : Signature}
    (left : Implementation σ) (right : Implementation τ) :
    semantics (sumImplementation left right) = sumSemantics (semantics left) (semantics right) := by
  funext op
  cases op <;> rfl

/-- A one-bit output word is exactly recovered after observing its sole bit. -/
theorem singletonBits_law_roundtrip (law : FiniteRealLaw (Bits 1)) :
    (law.map (fun value => value 0)).map (fun bit (_ : Fin 1) => bit) = law := by
  apply eq_of_expect_eq
  intro test
  rw [expect_map, expect_map]
  apply expect_congr
  intro value
  congr 1
  funext i
  exact congrArg value (Subsingleton.elim 0 i)

theorem fairBit_singleton_law (input : Bits 0) :
    fairBit.law input = (uniform Bool).map (fun bit (_ : Fin 1) => bit) := by
  rw [← fairBit_bool_law input]
  exact (singletonBits_law_roundtrip _).symm

namespace Common

/-- Only the measured classical output of the actual fresh program is exposed. -/
noncomputable def rawKernel {n : Nat} (fresh : Primitive n 1) (x : Bits n) :
    FiniteRealLaw Bool := (fresh.law x).map (fun value => value 0)

def backendImplementation {L k w contextWidth tapeWidth : Nat}
    (fresh : Primitive (contextWidth + L * w) 1) :
    Implementation (backendSignature L k w contextWidth tapeWidth)
  | .freshPrepEval => fresh
  | .fairBit => fairBits 1
  | .payloadTape => fairBits tapeWidth
  | .menuTape => fairBits k

/-- Every backend input word is passed unchanged to the concrete fresh decoder. -/
theorem backendImplementation_semantics {L k w contextWidth tapeWidth : Nat}
    (fresh : Primitive (contextWidth + L * w) 1) :
    semantics (backendImplementation (k := k) (tapeWidth := tapeWidth) fresh) =
      backendSemantics (k := k) (tapeWidth := tapeWidth) (decodeFromFlat (rawKernel fresh)) := by
  funext op input
  cases op with
  | freshPrepEval =>
      rw [backendSemantics_decodeFromFlat]
      exact (singletonBits_law_roundtrip (fresh.law input)).symm
  | fairBit => exact fairBit_singleton_law input
  | payloadTape => exact fairBits_law tapeWidth input
  | menuTape => exact fairBits_law k input

/-- Each outer operation also has an actual bounded gate program. -/
def implementation {σ : Signature} {L k w contextWidth tapeWidth : Nat}
    (outer : Implementation σ) (fresh : Primitive (contextWidth + L * w) 1) :
    Implementation (EncodedCommonOracle.signature σ L k w contextWidth tapeWidth) :=
  sumImplementation outer (backendImplementation fresh)

theorem implementation_semantics {σ : Signature} {L k w contextWidth tapeWidth : Nat}
    (outer : Implementation σ) (fresh : Primitive (contextWidth + L * w) 1) :
    semantics (implementation (k := k) (tapeWidth := tapeWidth) outer fresh) =
      sumSemantics (semantics outer)
        (backendSemantics (k := k) (tapeWidth := tapeWidth) (decodeFromFlat (rawKernel fresh))) := by
  rw [implementation, semantics_sumImplementation, backendImplementation_semantics]

/-- Compile a whole source circuit using only the actual outer, fresh-decoder,
and fair-sampling gate programs. -/
def compile {σ : Signature} {L k w contextWidth tapeWidth n m : Nat}
    (outer : Implementation σ) (fresh : Primitive (contextWidth + L * w) 1)
    (circuit : EncodedOracleDAG.Circuit
      (EncodedCommonOracle.signature σ L k w contextWidth tapeWidth) n m) : Primitive n m :=
  flatCompile (implementation outer fresh) circuit

/-- Exact output law of the single flat program, on all source input words. -/
theorem compile_law {σ : Signature} {L k w contextWidth tapeWidth n m : Nat}
    (outer : Implementation σ) (fresh : Primitive (contextWidth + L * w) 1)
    (circuit : EncodedOracleDAG.Circuit
      (EncodedCommonOracle.signature σ L k w contextWidth tapeWidth) n m) (x : Bits n) :
    (compile outer fresh circuit).law x =
      circuit.eval (sumSemantics (semantics outer)
        (backendSemantics (k := k) (tapeWidth := tapeWidth) (decodeFromFlat (rawKernel fresh)))) x := by
  rw [compile, flatCompile_law, implementation_semantics]

/-- Exact instruction counts for the implemented backend operations. -/
theorem backendImplementation_code_length {L k w contextWidth tapeWidth : Nat}
    (fresh : Primitive (contextWidth + L * w) 1) (op : Backend) :
    ((backendImplementation (k := k) (tapeWidth := tapeWidth) fresh) op).code.length =
      match op with
      | .freshPrepEval => fresh.code.length
      | .fairBit => 2
      | .payloadTape => 2 * tapeWidth
      | .menuTape => 2 * k := by
  cases op <;> simp [backendImplementation]

/-- The measured resources include each fair sampler's literal wire encodings. -/
theorem backendImplementation_measuredResource {L k w contextWidth tapeWidth : Nat}
    (fresh : Primitive (contextWidth + L * w) 1) (op : Backend) :
    ((backendImplementation (k := k) (tapeWidth := tapeWidth) fresh) op).measuredResource =
      match op with
      | .freshPrepEval => fresh.measuredResource
      | .fairBit => 33
      | .payloadTape => tapeWidth * tapeWidth + 24 * tapeWidth + 8
      | .menuTape => k * k + 24 * k + 8 := by
  cases op with
  | freshPrepEval => rfl
  | fairBit => exact fairBits_measuredResource 1
  | payloadTape => exact fairBits_measuredResource tapeWidth
  | menuTape => exact fairBits_measuredResource k

end Common
end NuSeal.QuantumOracleBackend

#print axioms NuSeal.QuantumOracleBackend.singletonBits_law_roundtrip
#print axioms NuSeal.QuantumOracleBackend.Common.backendImplementation_semantics
#print axioms NuSeal.QuantumOracleBackend.Common.implementation_semantics
#print axioms NuSeal.QuantumOracleBackend.Common.compile_law
#print axioms NuSeal.QuantumOracleBackend.Common.backendImplementation_measuredResource
