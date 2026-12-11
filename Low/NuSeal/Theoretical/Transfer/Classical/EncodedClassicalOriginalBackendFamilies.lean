import Theoretical.Transfer.Classical.EncodedClassicalOriginalBackendBudget
import Theoretical.Transfer.Encoded.EncodedOriginalControllerResourcesSyntax

/-! Classical polynomial compilation from the unchanged source syntax counts
and the actual classical primitive prices. -/
noncomputable section
namespace NuSeal.ClassicalOracleBackend.Primitive

abbrev measuredResource {n m : Nat} (p : ClassicalOracleBackend.Primitive n m) : Nat :=
  ClassicalOracleBackend.measuredResource p

end NuSeal.ClassicalOracleBackend.Primitive

namespace NuSeal.EncodedClassicalOriginalBackendFamilies
open EncodedOracleDAG WrapperResources ClassicalOracleBackend
open EncodedClassicalOriginalBackendBudget

theorem oracleCost_polynomiallyBounded {sig : Nat → Signature}
    {inputs outputs : Nat → Nat}
    (c : ∀ N, Circuit (sig N) (inputs N) (outputs N)) (price : ∀ N, (sig N).Op → Nat)
    (hcalls : PolynomiallyBounded (fun N => (c N).program.calls))
    (bound : Monomial) (hbound : ∀ N op, price N op ≤ bound.eval N) :
    PolynomiallyBounded (fun N => (c N).program.oracleCost (price N)) :=
  polynomiallyBounded_of_le
    (polynomiallyBounded_mul hcalls ⟨bound, fun _ => Nat.le_refl _⟩)
    (fun N => EncodedExtractionController.Resources.program_cost_le_calls
      (c N).program (price N) (bound.eval N) (hbound N))

/-- Complete physical classical resource closure. A measured primitive price
already bounds both all of its tape bits and all inlined gates with guards. -/
theorem compiled_polynomialFamily {sig : Nat → Signature}
    {inputs outputs : Nat → Nat}
    (impl : ∀ N, Implementation (sig N))
    (c : ∀ N, Circuit (sig N) (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hc : PolynomiallyBounded (fun N => (c N).program.constants))
    (hg : PolynomiallyBounded (fun N => (c N).program.gates))
    (hcost : PolynomiallyBounded (fun N =>
      (c N).program.oracleCost (fun op => measuredResource (impl N op)))) :
    PolynomialFamily (fun N => ClassicalOracleBackend.compiledPrimitive (impl N) (c N)) := by
  apply ClassicalOracleBackend.compiled_polynomialFamily impl c hi ho hc hg
  · apply polynomiallyBounded_of_le hcost
    intro N
    apply oracleCost_le
    intro op
    unfold measuredResource
    omega
  · apply polynomiallyBounded_of_le
      (polynomiallyBounded_mul (polynomiallyBounded_const 2) hcost)
    intro N
    rw [← oracleCost_mul]
    apply oracleCost_le
    intro op
    unfold measuredResource
    omega

end NuSeal.EncodedClassicalOriginalBackendFamilies

#print axioms NuSeal.EncodedClassicalOriginalBackendFamilies.oracleCost_polynomiallyBounded
#print axioms NuSeal.EncodedClassicalOriginalBackendFamilies.compiled_polynomialFamily

#print axioms NuSeal.ClassicalOracleBackend.Primitive.measuredResource
