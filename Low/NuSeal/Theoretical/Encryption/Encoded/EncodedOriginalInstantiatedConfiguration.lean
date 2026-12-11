import Theoretical.Primitives.Interfaces.EncodedOriginalNativeIOCapacity
import Theoretical.Transfer.Encoded.EncodedOriginalNativePerfectMain

/-! One fully constructed honest configuration of the original native scheme.
For this explicitly named instance, both outer and image OT roles are N ↦ N.
The source role is chosen from the original source capacities before the
actual source evaluator graph is built; the GC role is chosen afterwards from
that honest graph and the native image OT. All four iO fits are proved here.
No attacker, fresh decoder, threshold, good-index set or testing budget enters
this construction. Previously supplied roles in older theorems are unchanged. -/
noncomputable section
namespace NuSeal.EncodedOriginalInstantiatedConfiguration
open WrapperResources UniversalNand
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator

/-- An explicit legal OT-role choice for this instance, not an implicit rewrite. -/
def otRole (N : Nat) : Nat := N

theorem otRole_polynomial : PolynomiallyBounded otRole := by
  refine ⟨⟨1,1⟩, fun N => ?_⟩
  simp [otRole, Monomial.eval]

@[simp] theorem otRole_lower (N : Nat) : N ≤ otRole N := Nat.le_refl _

@[simp] theorem otRole_upper (N : Nat) : otRole N ≤ N^1 := by simp [otRole]

/-- Honest configuration certificates follow the required dependency order. -/
structure Configuration (ot : OTFamily) (io : IOFamily) (evaluator : EvaluatorFamily io) where
  sourceRole : Nat → Nat
  sourcePolynomial : PolynomiallyBounded sourceRole
  sourceLower : ∀ N, N ≤ sourceRole N
  sourceInputFits : ∀ N, SourceProgramSerialization.sourceFamilyLength N ≤ io.nativeInputs (sourceRole N)
  sourceGateFits : ∀ N, 3+SourceProgramSerialization.sourceFamilyCapacity N ≤ io.nativeGates (sourceRole N)
  sourceUpper : ∃ D cutoff : Nat, 1 ≤ D ∧ ∀ N, cutoff ≤ N → sourceRole N ≤ N^D
  gcRole : Nat → Nat
  gcPolynomial : PolynomiallyBounded gcRole
  gcLower : ∀ N, N ≤ gcRole N
  gcInputFits : ∀ N, EncodedOriginalNativeMain.gcInputs
    (evaluator.sourceGraph sourceRole sourceInputFits N) N (ot.receiverTape (otRole N)) ≤
      io.nativeInputs (gcRole N)
  gcGateFits : ∀ N, 3+EncodedOriginalNativeMain.gcGates
    (evaluator.sourceGraph sourceRole sourceInputFits N) N (ot.keyWidth (otRole N))
    (ot.programs (otRole N)).firstCircuit.gates ≤ io.nativeGates (gcRole N)
  gcUpper : ∃ D cutoff : Nat, 1 ≤ D ∧ ∀ N, cutoff ≤ N → gcRole N ≤ N^D

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

/-- The actual source and GC role choices exist from honest code data alone. -/
theorem configuration_nonempty :
    Nonempty (Configuration ot (IOFamily.standard obfuscate hObfuscate) evaluator) := by
  obtain ⟨sourceRole,hsourcePoly,hsourceLower,hsourceFits,hsourceUpper⟩ :=
    EncodedOriginalNativeIOCapacity.sourceRole_standard_exists obfuscate hObfuscate
  let sourceInputFits := fun N => (hsourceFits N).1
  let sourceGateFits := fun N => (hsourceFits N).2
  let graph := evaluator.sourceGraph sourceRole sourceInputFits
  have hm := evaluator.sourceGraph_polynomial sourceRole hsourcePoly sourceInputFits
  obtain ⟨gcRole,hgcPoly,hgcLower,hgcFits,hgcUpper⟩ :=
    EncodedOriginalNativeIOCapacity.gcRole_standard_exists obfuscate hObfuscate
      graph hm ot otRole otRole_polynomial
  exact ⟨{
    sourceRole := sourceRole
    sourcePolynomial := hsourcePoly
    sourceLower := hsourceLower
    sourceInputFits := sourceInputFits
    sourceGateFits := sourceGateFits
    sourceUpper := hsourceUpper
    gcRole := gcRole
    gcPolynomial := hgcPoly
    gcLower := hgcLower
    gcInputFits := fun N => (hgcFits N).1
    gcGateFits := fun N => (hgcFits N).2
    gcUpper := hgcUpper
  }⟩

/-- One selected public configuration; its arguments contain no attack data. -/
def configuration : Configuration ot (IOFamily.standard obfuscate hObfuscate) evaluator :=
  Classical.choice (configuration_nonempty obfuscate hObfuscate evaluator ot)

/-- Actual evaluator used by this configuration, with no caller-supplied g. -/
def graph (N : Nat) := evaluator.sourceGraph
  (configuration obfuscate hObfuscate evaluator ot).sourceRole
  (configuration obfuscate hObfuscate evaluator ot).sourceInputFits N

/-- Its actual graph size is derived from the same honest data. -/
theorem graph_polynomial : PolynomiallyBounded (evaluator.sourceWires
    (configuration obfuscate hObfuscate evaluator ot).sourceRole
    (configuration obfuscate hObfuscate evaluator ot).sourceInputFits) :=
  evaluator.sourceGraph_polynomial _ (configuration obfuscate hObfuscate evaluator ot).sourcePolynomial _

/-- All four honest roles satisfy the original lower-bound convention globally. -/
theorem roles_lower (N : Nat) :
    N ≤ (configuration obfuscate hObfuscate evaluator ot).sourceRole N ∧
    N ≤ otRole N ∧ N ≤ otRole N ∧
    N ≤ (configuration obfuscate hObfuscate evaluator ot).gcRole N :=
  ⟨(configuration obfuscate hObfuscate evaluator ot).sourceLower N,
    otRole_lower N, otRole_lower N, (configuration obfuscate hObfuscate evaluator ot).gcLower N⟩

end NuSeal.EncodedOriginalInstantiatedConfiguration

#print axioms NuSeal.EncodedOriginalInstantiatedConfiguration.otRole
#print axioms NuSeal.EncodedOriginalInstantiatedConfiguration.otRole_polynomial
#print axioms NuSeal.EncodedOriginalInstantiatedConfiguration.otRole_lower
#print axioms NuSeal.EncodedOriginalInstantiatedConfiguration.otRole_upper
#print axioms NuSeal.EncodedOriginalInstantiatedConfiguration.Configuration
#print axioms NuSeal.EncodedOriginalInstantiatedConfiguration.configuration_nonempty
#print axioms NuSeal.EncodedOriginalInstantiatedConfiguration.configuration
#print axioms NuSeal.EncodedOriginalInstantiatedConfiguration.graph
#print axioms NuSeal.EncodedOriginalInstantiatedConfiguration.graph_polynomial
#print axioms NuSeal.EncodedOriginalInstantiatedConfiguration.roles_lower
