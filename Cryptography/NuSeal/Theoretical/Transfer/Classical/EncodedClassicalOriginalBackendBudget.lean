import Theoretical.Transfer.Classical.ClassicalOracleBackendResources
import Theoretical.Transfer.Quantum.QuantumOracleBackendFlatBudget

/-! A fixed scalar bound for the actual classical lowering of any encoded
oracle DAG. The charge includes all random bits, NAND wires, literal circuit,
complete finite control and physical execution time. Source-level envelopes
can therefore be reused without a quantum implementation assumption. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
noncomputable section
namespace NuSeal.EncodedClassicalOriginalBackendBudget
open EncodedOracleDAG WrapperResources ClassicalOracleBackend

def literalBudget (A : Nat) : Nat :=
  2*A+A*(2*(3*A)+3)+A*(3*A+2)+3

def primitiveBudget (A : Nat) : Nat :=
  7*A+literalBudget A+434*(literalBudget A+30)^2+24*(2*A+literalBudget A)^2

theorem primitive_measuredResource_le {n m : Nat} (p : Primitive n m) (A : Nat)
    (hn : n ≤ A) (hm : m ≤ A) (hc : p.coins ≤ A) (hg : p.circuit.gates ≤ A) :
    measuredResource p ≤ primitiveBudget A := by
  have hraw : n+p.coins ≤ 2*A := by omega
  have hw : p.circuit.wires ≤ 3*A := by
    have h := p.circuit.program.wire_count
    change p.circuit.wires = n+p.coins+p.circuit.gates at h
    omega
  have hl : NandTM2Framing.literalSize p.circuit ≤ literalBudget A := by
    apply (NandTM2Framing.literalSize_le p.circuit).trans
    unfold literalBudget
    gcongr <;> omega
  have hcontrol := ConcreteFramedVerifierTM2.controlBits_bound p.circuit
  have ht := NandTM2Framing.totalClock_le p.circuit (fun _ => false)
  simp only [List.length_ofFn] at ht
  have hcBound : (ConcreteFramedVerifierTM2.controlBits p.circuit).length ≤
      434*(literalBudget A+30)^2 := hcontrol.trans (by gcongr)
  have htBound : NandTM2Framing.totalClock p.circuit ≤
      24*(2*A+literalBudget A)^2 := ht.trans (by gcongr)
  unfold measuredResource primitiveBudget
  calc
    _ ≤ 7*A+NandTM2Framing.literalSize p.circuit+
        (ConcreteFramedVerifierTM2.controlBits p.circuit).length+
        NandTM2Framing.totalClock p.circuit := by omega
    _ ≤ _ := by gcongr

theorem index_polynomiallyBounded : PolynomiallyBounded (fun N => N) :=
  ⟨⟨1,1⟩, fun N => by simp [Monomial.eval]⟩

theorem literalBudget_polynomiallyBounded : PolynomiallyBounded literalBudget := by
  unfold literalBudget
  repeat first
    | exact index_polynomiallyBounded
    | apply polynomiallyBounded_add
    | apply polynomiallyBounded_mul
    | exact polynomiallyBounded_const _

theorem primitiveBudget_polynomiallyBounded : PolynomiallyBounded primitiveBudget := by
  have hl := literalBudget_polynomiallyBounded
  have hp := NandMachineFamilyResources.polynomiallyBounded_pow
    (polynomiallyBounded_add hl (polynomiallyBounded_const 30)) 2
  have ht := NandMachineFamilyResources.polynomiallyBounded_pow
    (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 2) index_polynomiallyBounded) hl) 2
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_mul (polynomiallyBounded_const 7) index_polynomiallyBounded) hl)
      (polynomiallyBounded_mul (polynomiallyBounded_const 434) hp))
    (polynomiallyBounded_mul (polynomiallyBounded_const 24) ht)

theorem oracleCost_le {σ : Signature} {n w : Nat} (p : Program σ n w)
    (left right : σ.Op → Nat) (h : ∀ op, left op ≤ right op) :
    p.oracleCost left ≤ p.oracleCost right := by
  induction p with
  | inputs => rfl
  | const prev bit ih => exact ih
  | nand prev l r ih => exact ih
  | oracle prev op args enable ih => exact Nat.add_le_add ih (h op)

theorem oracleCost_mul {σ : Signature} {n w : Nat} (p : Program σ n w)
    (price : σ.Op → Nat) (a : Nat) :
    p.oracleCost (fun op => a*price op) = a*p.oracleCost price := by
  induction p with
  | inputs => simp [Program.oracleCost]
  | const prev bit ih => exact ih
  | nand prev l r ih => exact ih
  | oracle prev op args enable ih => simp only [Program.oracleCost, ih, Nat.mul_add]

def compileBudget (A : Nat) : Nat := primitiveBudget (6*A+1)

theorem compileBudget_polynomiallyBounded : PolynomiallyBounded compileBudget :=
  polynomiallyBounded_comp (f := primitiveBudget) (g := fun N => 6*N+1)
    primitiveBudget_polynomiallyBounded
    (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 6) index_polynomiallyBounded)
      (polynomiallyBounded_const 1))

/-- The same five-part scalar source envelope used by the DAG syntax layer
now pays for a real classical machine. The primitive price is its actual
classical measured resource, rather than any quantum acceptance class. -/
theorem compiled_measuredResource_le_of_sum_le {σ : Signature}
    (impl : Implementation σ) {n m : Nat} (c : EncodedOracleDAG.Circuit σ n m)
    (A : Nat)
    (h : n+m+c.wires+QuantumOracleBackend.flatSteps c.program+
      c.program.oracleCost (fun op => measuredResource (impl op)) ≤ A) :
    measuredResource (compiledPrimitive impl c) ≤ compileBudget A := by
  have hcoins : coins impl c.program ≤ A := by
    unfold coins
    apply (oracleCost_le c.program (fun op => (impl op).coins)
      (fun op => measuredResource (impl op)) (fun op => ?_)).trans (show _ ≤ A by omega)
    unfold measuredResource
    omega
  have hprimitive : c.program.oracleCost
      (fun op => (impl op).circuit.gates+2*σ.outputArity op) ≤ 2*A := by
    apply (oracleCost_le c.program _
      (fun op => 2*measuredResource (impl op)) (fun op => ?_)).trans
      (by rw [oracleCost_mul]; omega)
    unfold measuredResource
    omega
  have hg : (compiledPrimitive impl c).circuit.gates ≤ 6*A := by
    change (compile impl c).gates ≤ _
    rw [gates_compile]
    have hh := gateCount_le impl c.program
    unfold QuantumOracleBackend.flatSteps at h
    omega
  apply primitive_measuredResource_le (compiledPrimitive impl c) (6*A+1)
  · omega
  · omega
  · change 1+coins impl c.program ≤ _
    omega
  · omega

end NuSeal.EncodedClassicalOriginalBackendBudget

#print axioms NuSeal.EncodedClassicalOriginalBackendBudget.literalBudget
#print axioms NuSeal.EncodedClassicalOriginalBackendBudget.primitiveBudget
#print axioms NuSeal.EncodedClassicalOriginalBackendBudget.primitive_measuredResource_le
#print axioms NuSeal.EncodedClassicalOriginalBackendBudget.literalBudget_polynomiallyBounded
#print axioms NuSeal.EncodedClassicalOriginalBackendBudget.primitiveBudget_polynomiallyBounded
#print axioms NuSeal.EncodedClassicalOriginalBackendBudget.oracleCost_le
#print axioms NuSeal.EncodedClassicalOriginalBackendBudget.oracleCost_mul
#print axioms NuSeal.EncodedClassicalOriginalBackendBudget.compileBudget
#print axioms NuSeal.EncodedClassicalOriginalBackendBudget.compileBudget_polynomiallyBounded
#print axioms NuSeal.EncodedClassicalOriginalBackendBudget.compiled_measuredResource_le_of_sum_le

#print axioms NuSeal.EncodedClassicalOriginalBackendBudget.index_polynomiallyBounded
