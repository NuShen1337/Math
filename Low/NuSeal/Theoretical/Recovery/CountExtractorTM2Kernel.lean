import Theoretical.Recovery.CountExtractorTM2
import Theoretical.Recovery.KernelExecutionExtraction

/-!
# The named count call is the certified ordinary-input TM2

This adapter identifies the existing count call's deterministic law with the
observation of the actual compiled machine trace. It supplies no replacement
sampling law and makes no assumption that the other primitive calls run in
polynomial time. The original positive sample budget is used unchanged.
-/
namespace NuSeal.CountExtractorTM2
open CountExtractorCircuit FiniteRealLaw Turing Computability

/-- Point-mass law obtained by observing the concrete machine, not an ideal
arithmetic opcode. The default decoder branch is unreachable by `runOutput_eq`. -/
noncomputable def countKernel (length n : Nat) (hn : 0 < n)
    (samples : Fin (length + 2) → Fin n → Bool) : FiniteRealLaw (Fin length → Bool) :=
  pure (machineCount length n hn (flatten samples))

theorem countKernel_eq (length n : Nat) (hn : 0 < n)
    (samples : Fin (length + 2) → Fin n → Bool) :
    countKernel length n hn samples = pure (countExtractor samples) := by
  rw [countKernel, machineCount_flatten]

/-- Exact discharge of the original named deterministic count subroutine. -/
theorem count_call_law
    {Pub Desc Cipher : Type} [Fintype Desc] [Fintype Cipher]
    {payloadLength witnessLength n : Nat}
    (P : KernelExecution.Primitives Pub Desc Cipher payloadLength witnessLength)
    (hn : 0 < n) (samples : Fin (witnessLength + 2) → Fin n → Bool) :
    P.law (.count samples) = countKernel witnessLength n hn samples := by
  rw [countKernel_eq]
  rfl

/-- Its actual Boolean TM2 trace is bounded by the explicit polynomial clock. -/
def count_call_outputsInTime
    {witnessLength n : Nat} (hn : 0 < n)
    (samples : Fin (witnessLength + 2) → Fin n → Bool) :
    TM2OutputsInTime (machine witnessLength n hn)
      ((samplesEncoding witnessLength n).encode samples)
      (some (List.ofFn (countExtractor samples))) (timeBudget witnessLength n) :=
  outputsInTime witnessLength n hn samples

/-- The count operation at the original sample schedule needs no new positivity
premise beyond the existing positive threshold and security parameter. -/
theorem actual_count_call_law
    {Pub Desc Cipher : Type} [Fintype Desc] [Fintype Cipher]
    {payloadLength witnessLength : Nat}
    (P : KernelExecution.Primitives Pub Desc Cipher payloadLength witnessLength)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa)
    (samples : Fin (witnessLength + 2) →
      Fin (PublicExtraction.samplesPerQuery payloadLength witnessLength a0 kappa) → Bool) :
    P.law (.count samples) =
      countKernel witnessLength
        (PublicExtraction.samplesPerQuery payloadLength witnessLength a0 kappa)
        (samplesPerQuery_pos _ _ _ _ ha hk) samples :=
  count_call_law P _ samples

/-- Any complete (possibly correlated) table law has the same count-call output
law when the abstract point mass is replaced by the proved machine trace. -/
theorem bind_countKernel (length n : Nat) (hn : 0 < n)
    (μ : FiniteRealLaw (Fin (length + 2) → Fin n → Bool)) :
    μ.bind (countKernel length n hn) = μ.map countExtractor := by
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind, countKernel_eq, expect_pure, expect_map]

#print axioms count_call_law
#print axioms count_call_outputsInTime
#print axioms actual_count_call_law
#print axioms bind_countKernel

end NuSeal.CountExtractorTM2
