import Theoretical.Circuits.QuantumOracleBackendFlatDAG

/-!
# A uniform scalar budget for flattened oracle circuits

The envelope is fixed before choosing a circuit or its primitive implementation.
The oracle charge uses the measured resources of the actual finite primitives,
including their literal code and advice. No family-dependent choice of a
polynomial is used to bound an individual circuit.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG WrapperResources

/-- A fixed polynomial covering code, literal operands, and both workspaces. -/
def flatCompileBudget (A : Nat) : Nat := 256 * (A + 1) ^ 4

theorem flatCompileBudget_mono : Monotone flatCompileBudget := by
  intro A B h
  exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 4)

theorem flatCompileBudget_polynomiallyBounded : PolynomiallyBounded flatCompileBudget :=
  ⟨⟨256, 4⟩, fun _ => Nat.le_refl _⟩

theorem flatCompileBudget_comp_polynomiallyBounded {A : Nat → Nat}
    (hA : PolynomiallyBounded A) : PolynomiallyBounded (fun N => flatCompileBudget (A N)) :=
  polynomiallyBounded_comp flatCompileBudget_polynomiallyBounded hA

/-- Pointwise compilation budget, uniform over every source circuit and every
actual implementation satisfying the same five scalar bounds. -/
theorem flatCompile_measuredResource_le {σ : Signature} (impl : Implementation σ)
    {n m : Nat} (c : EncodedOracleDAG.Circuit σ n m) (A : Nat)
    (hn : n ≤ A) (hm : m ≤ A) (hw : c.wires ≤ A)
    (hs : flatSteps c.program ≤ A)
    (hp : c.program.oracleCost (fun op => (impl op).measuredResource) ≤ A) :
    (flatCompile impl c).measuredResource ≤ flatCompileBudget A := by
  let p := flatCompile impl c
  let C := A * (A + 1) + A
  let Q := A + A
  let L := A * (2 * A + 1) + 3 * A
  have hd := flatProgram_dimensions_le impl c.program A hw
  have hc : p.classicalPrivate ≤ C := by
    exact hd.1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hs) hp)
  have hq : p.quantumExtra ≤ Q := by
    exact hd.2.1.trans (Nat.add_le_add hs hp)
  have hl : p.code.length ≤ L := by
    exact hd.2.2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hs)
      (Nat.mul_le_mul_left 3 hp))
  have hlit : p.literal.length ≤ A + A + C + Q + 5 +
      L * (4 * (A + C) + 2 * Q + 12) + A * (A + C) := by
    apply p.literal_length_le.trans
    gcongr
  change p.measuredResource ≤ flatCompileBudget A
  calc
    p.measuredResource ≤ A + A + C + (Q + 1) +
        (A + C + (Q + 1) + 2 * L + A + (Q + 1)) +
        (A + A + C + Q + 5 + L * (4 * (A + C) + 2 * Q + 12) +
          A * (A + C)) := by
      unfold Primitive.measuredResource Primitive.circuitClock
      gcongr
    _ ≤ flatCompileBudget A := by
      dsimp [C, Q, L, flatCompileBudget]
      ring_nf
      omega

/-- A single source-and-primitive sum can supply all five scalar premises. -/
theorem flatCompile_measuredResource_le_of_sum_le {σ : Signature}
    (impl : Implementation σ) {n m : Nat} (c : EncodedOracleDAG.Circuit σ n m)
    (A : Nat)
    (h : n + m + c.wires + flatSteps c.program +
      c.program.oracleCost (fun op => (impl op).measuredResource) ≤ A) :
    (flatCompile impl c).measuredResource ≤ flatCompileBudget A := by
  apply flatCompile_measuredResource_le impl c A <;> omega

/-- The same polynomial is chosen before the index, signature, circuit, or
primitive advice. This preserves the order needed for uniform admission. -/
theorem flatCompile_uniform_polynomialBudget {A : Nat → Nat}
    (hA : PolynomiallyBounded A) :
    ∃ budget : Monomial, ∀ N {σ : Signature} (impl : Implementation σ)
      {n m : Nat} (c : EncodedOracleDAG.Circuit σ n m),
      n ≤ A N → m ≤ A N → c.wires ≤ A N → flatSteps c.program ≤ A N →
      c.program.oracleCost (fun op => (impl op).measuredResource) ≤ A N →
      (flatCompile impl c).measuredResource ≤ budget.eval N := by
  obtain ⟨budget, hb⟩ := flatCompileBudget_comp_polynomiallyBounded hA
  refine ⟨budget, ?_⟩
  intro N σ impl n m c hn hm hw hs hp
  exact (flatCompile_measuredResource_le impl c (A N) hn hm hw hs hp).trans (hb N)

end NuSeal.QuantumOracleBackend

#print axioms NuSeal.QuantumOracleBackend.flatCompileBudget
#print axioms NuSeal.QuantumOracleBackend.flatCompileBudget_mono
#print axioms NuSeal.QuantumOracleBackend.flatCompileBudget_polynomiallyBounded
#print axioms NuSeal.QuantumOracleBackend.flatCompileBudget_comp_polynomiallyBounded
#print axioms NuSeal.QuantumOracleBackend.flatCompile_measuredResource_le
#print axioms NuSeal.QuantumOracleBackend.flatCompile_measuredResource_le_of_sum_le
#print axioms NuSeal.QuantumOracleBackend.flatCompile_uniform_polynomialBudget
