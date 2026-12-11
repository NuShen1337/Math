import Theoretical.Recovery.EncodedExtractionControllerH
import Theoretical.Primitives.EncodedKEEncryptionResources

/-! Structural resource identities for the exact once-H extraction controller.
Every count is read from the actual program syntax. -/
namespace NuSeal.EncodedExtractionController.Resources
open EncodedOracleDAG
open scoped BigOperators

variable {σ : Signature} {p d c length n : Nat}

theorem program_resources_le_wires {a w : Nat} (q : Program σ a w) :
    q.constants ≤ w ∧ q.gates ≤ w ∧ q.oracleWires ≤ w := by
  have h := q.wire_count
  omega

theorem program_cost_le_calls {a w : Nat} (q : Program σ a w)
    (price : σ.Op → Nat) (bound : Nat) (h : ∀ op, price op ≤ bound) :
    q.oracleCost price ≤ q.calls * bound := by
  induction q with
  | inputs => simp [Program.oracleCost, Program.calls]
  | const prev bit ih => exact ih
  | nand prev left right ih => exact ih
  | oracle prev op args enable ih =>
      simp only [Program.oracleCost, Program.calls, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ih (h op)

theorem constants_sampleTable (queries : Fin (length+2) → Circuit σ c 1) (n : Nat) :
    (sampleTable queries n).program.constants =
      ∑ row, n*(queries row).program.constants := by
  simp [sampleTable,repeatQuery,Circuit.mapOutput]

theorem gates_sampleTable (queries : Fin (length+2) → Circuit σ c 1) (n : Nat) :
    (sampleTable queries n).program.gates =
      ∑ row, n*(queries row).program.gates := by
  simp [sampleTable,repeatQuery,Circuit.mapOutput]

set_option backward.isDefEq.respectTransparency false in
theorem onceTest_constants (prepare : NandArithmetic.Circuit (p+d) c)
    (queries : Fin (length+2) → Circuit σ c 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (p+(length+2)*n) 1) :
    (onceTest prepare queries n verifyTable).program.constants =
      1 + ∑ row, n*(queries row).program.constants := by
  simp [onceTest,publicTest,Circuit.keepInput,Circuit.ofNand,constants_sampleTable,hCall]

set_option backward.isDefEq.respectTransparency false in
theorem onceTest_gates (prepare : NandArithmetic.Circuit (p+d) c)
    (queries : Fin (length+2) → Circuit σ c 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (p+(length+2)*n) 1) :
    (onceTest prepare queries n verifyTable).program.gates =
      prepare.gates + (∑ row, n*(queries row).program.gates) + verifyTable.gates := by
  simp [onceTest,publicTest,Circuit.keepInput,Circuit.ofNand,gates_sampleTable,hCall,
    NandArithmetic.Circuit.gates]

set_option backward.isDefEq.respectTransparency false in
theorem onceTest_calls (prepare : NandArithmetic.Circuit (p+d) c)
    (queries : Fin (length+2) → Circuit σ c 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (p+(length+2)*n) 1) :
    (onceTest prepare queries n verifyTable).program.calls =
      1 + ∑ row, n*(queries row).program.calls := by
  simp [onceTest,publicTest_calls,hCall]

set_option backward.isDefEq.respectTransparency false in
theorem onceTest_oracleWires (prepare : NandArithmetic.Circuit (p+d) c)
    (queries : Fin (length+2) → Circuit σ c 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (p+(length+2)*n) 1) :
    (onceTest prepare queries n verifyTable).program.oracleWires =
      d + ∑ row, n*(queries row).program.oracleWires := by
  rw [EncodedKEEncryption.oracleWires_eq_cost,onceTest,publicTest_cost]
  simp only [hCall,Circuit.oracleCost_oracle,Circuit.oracleCost_inl]
  change d + ∑ row, n*(queries row).program.oracleCost σ.outputArity = _
  simp only [← EncodedKEEncryption.oracleWires_eq_cost]

theorem sum_samples_le (f : Fin (length+2) → Nat) (n bound : Nat)
    (h : ∀ row, f row ≤ bound) :
    (∑ row, n*f row) ≤ (length+2)*n*bound := by
  calc
    _ ≤ ∑ _ : Fin (length+2), n*bound :=
      Finset.sum_le_sum (fun row _ => Nat.mul_le_mul_left n (h row))
    _ = _ := by simp [Nat.mul_assoc]

/-- A uniform query envelope yields every measured whole-controller resource. -/
theorem onceTest_resources_le (prepare : NandArithmetic.Circuit (p+d) c)
    (queries : Fin (length+2) → Circuit σ c 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (p+(length+2)*n) 1) (bound : Nat)
    (h : ∀ row, (queries row).wires+(queries row).program.calls ≤ bound) :
    let t := onceTest prepare queries n verifyTable
    let samples := (length+2)*n*bound
    t.program.constants ≤ 1+samples ∧
    t.program.gates ≤ prepare.gates+samples+verifyTable.gates ∧
    t.program.calls ≤ 1+samples ∧
    t.program.oracleWires ≤ d+samples ∧
    t.wires ≤ p+(1+samples)+(prepare.gates+samples+verifyTable.gates)+(d+samples) := by
  have hc (row) : (queries row).program.constants ≤ bound := by
    have hw := program_resources_le_wires (queries row).program
    have hb := h row
    omega
  have hg (row) : (queries row).program.gates ≤ bound := by
    have hw := program_resources_le_wires (queries row).program
    have hb := h row
    omega
  have ho (row) : (queries row).program.oracleWires ≤ bound := by
    have hw := program_resources_le_wires (queries row).program
    have hb := h row
    omega
  have hcall (row) : (queries row).program.calls ≤ bound := by have hb := h row; omega
  have bc := sum_samples_le _ n bound hc
  have bg := sum_samples_le _ n bound hg
  have bo := sum_samples_le _ n bound ho
  have bcall := sum_samples_le _ n bound hcall
  dsimp only
  rw [onceTest_constants,onceTest_gates,onceTest_calls,onceTest_oracleWires]
  have hw := (onceTest prepare queries n verifyTable).program.wire_count
  rw [onceTest_constants,onceTest_gates,onceTest_oracleWires] at hw
  omega

end NuSeal.EncodedExtractionController.Resources

#print axioms NuSeal.EncodedExtractionController.Resources.program_resources_le_wires
#print axioms NuSeal.EncodedExtractionController.Resources.program_cost_le_calls
#print axioms NuSeal.EncodedExtractionController.Resources.constants_sampleTable
#print axioms NuSeal.EncodedExtractionController.Resources.gates_sampleTable
#print axioms NuSeal.EncodedExtractionController.Resources.onceTest_constants
#print axioms NuSeal.EncodedExtractionController.Resources.onceTest_gates
#print axioms NuSeal.EncodedExtractionController.Resources.onceTest_calls
#print axioms NuSeal.EncodedExtractionController.Resources.onceTest_oracleWires
#print axioms NuSeal.EncodedExtractionController.Resources.sum_samples_le
#print axioms NuSeal.EncodedExtractionController.Resources.onceTest_resources_le
