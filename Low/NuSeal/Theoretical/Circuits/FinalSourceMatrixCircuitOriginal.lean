import Theoretical.Recovery.FinalSourceMatrixCircuitRecovery

/-! # Raw-bit coverage and original-parameter resource bounds
All Boolean matrices are represented without a semantic compiler. Original
source input formatting is just the row-major permutation of its own bits.
-/
set_option maxHeartbeats 1000000
namespace NuSeal.FinalSourceMatrixCircuit
open Compiler NandArithmetic SourceEncoding SourceCircuitSemantics

/-- Every possible ordinary matrix-bit input describes a binary matrix. -/
def matrixOfBits {t r : Nat} (b : Fin (matrixLength t r) → Bool) : Fin t → Fin r → Int :=
  fun j i => if b (finProdFinEquiv (j, i)) then 1 else 0

theorem matrixOfBits_binary {t r : Nat} (b : Fin (matrixLength t r) → Bool) :
    BinaryMatrix (matrixOfBits b) := by
  intro j i
  cases h : b (finProdFinEquiv (j, i)) <;> simp [matrixOfBits, h]

@[simp] theorem matrixBits_matrixOfBits {t r : Nat} (b : Fin (matrixLength t r) → Bool) :
    matrixBits (matrixOfBits b) = b := by
  funext q
  simp only [matrixBits, matrixOfBits, Prod.mk.eta, Equiv.apply_symm_apply]
  by_cases h : b q = true <;> simp [h]

@[simp] theorem matrixOfBits_matrixBits {t r : Nat} (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) : matrixOfBits (matrixBits S) = S := by
  funext j i
  simp only [matrixOfBits, matrixBits, Equiv.symm_apply_apply]
  rcases hS j i with h | h <;> simp [h]

/-- The original source representation supplies exactly its own matrix bits. -/
@[simp] theorem matrixBits_matrix {t r : Nat} (S : SourcePaddingCircuit.Instance r t) :
    matrixBits (SourcePaddingCircuit.matrix S) =
      fun q => S (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := by
  funext q
  simp only [matrixBits, SourcePaddingCircuit.matrix]
  by_cases h : S (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 = true <;> simp []

/-- All source bitstrings are covered by the exact checker theorem. -/
theorem circuit_core_bits {r d t : Nat} (B F : Nat)
    (b : Fin (matrixLength t r) → Bool) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (circuit r d t B F).eval (Fin.append b (SourceCircuit.rawInputs x)) 0 = true ↔
      RingEncoding.CoefficientCoreRelation B F (matrixOfBits b) (decode B (toBinaryWord x)) := by
  simpa only [rawInputs, matrixBits_matrixOfBits] using
    circuit_core B F (matrixOfBits b) (matrixOfBits_binary b) x

/-- Addition/multiplication-only gate polynomial in dimensions and bit width. -/
def gatePolynomial (r d t b : Nat) : Nat :=
  t*d*(4*((r+1)*(2*b+5+19*(2*b+r*d+r+2))+1) +
    40*(2*b+r*d+r+2)+4) +
  r*d*(21*b*(2*b+1)+3+19*(2*b+r*d+r+2)) + 20*(2*b+r*d+r+2)+4

theorem gateBound_polynomial (r d t B : Nat) :
    gateBound r d t B = gatePolynomial r d t (magnitudeWidth B) := by
  unfold gateBound gatePolynomial rowCost rowSumCost SourceCircuit.normCost
    SourceCircuit.squareCost SourceCircuit.workWidth
  ring

/-- Degree-six polynomial in the original security parameter alone. -/
def originalCheckerGatePolynomial (N : Nat) : Nat :=
  gatePolynomial (N ^ 2) 256 (N ^ 2) (3*N+1)

theorem originalChecker_gates_le (N : Nat) (hN : 16 ≤ N) :
    (circuit (N ^ 2) 256 (N ^ 2) (generatedSourceParameters N hN).radius
      (generatedSourceParameters N hN).scale).gates ≤ originalCheckerGatePolynomial N := by
  refine (circuit_gates_le _ _ _ _ _).trans ?_
  rw [gateBound_polynomial]
  unfold originalCheckerGatePolynomial gatePolynomial
  have h := SourcePaddingCircuit.original_magnitudeWidth_le N hN
  gcongr

/-- Exact expansion witnesses the asserted degree without asymptotic notation. -/
theorem originalCheckerGatePolynomial_expansion (N : Nat) :
    originalCheckerGatePolynomial N =
      5000192*N^6 + 122880*N^5 + 9063680*N^4 + 294144*N^3 +
        169492*N^2 + 120*N + 84 := by
  unfold originalCheckerGatePolynomial gatePolynomial
  ring

/-- The raw source slots occupy exactly N^4 bits. -/
theorem original_matrixLength (N : Nat) : matrixLength (N ^ 2) (N ^ 2) = N ^ 4 := by
  unfold matrixLength
  ring

/-- Recovery-input formatting is only existing input copies and one seed bit. -/
theorem original_recoveryInputLength_le (N : Nat) (hN : 16 ≤ N) {s m : Nat}
    (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m) :
    recoveryInputLength g N (N ^ 2) (N ^ 2) ≤
      CompilerSignedPayload.compiledInputLength g N +
        SourcePaddingCircuit.originalLengthPolynomial N + N ^ 4 + 1 := by
  have h := SourcePaddingCircuit.originalLength_le_polynomial N hN
  unfold recoveryInputLength FinalRecoveryCircuit.inputLength
  rw [original_matrixLength]
  omega

end NuSeal.FinalSourceMatrixCircuit
