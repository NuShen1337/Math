import Theoretical.Transfer.Encoded.EncodedCommonOracleSample

/-! Exact physical wire counts for the raw-tape wrapper. -/
namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG
variable {σ : Signature} {L k w keyBits known contextWidth tapeWidth : Nat}

private theorem oracleCost_outputArity {σ : Signature} {n r : Nat} (p : Program σ n r) :
    p.oracleCost σ.outputArity = p.oracleWires := by
  induction p <;> simp_all [Program.oracleCost,Program.oracleWires]

/-- Two fresh payload tapes, one k-bit menu, L possible encryption outputs,
and the fresh decoder/fair output bits are exactly the oracle-produced wires. -/
theorem sampleCommonOracle_oracleWires (M : NandArithmetic.Circuit
    (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (sampleCommonOracle (k := k) M enc).program.oracleWires =
      2*tapeWidth+k+L*enc.program.oracleWires+2 := by
  rw [← oracleCost_outputArity,sampleCommonOracle_oracleCost]
  change 2*tapeWidth+k+L*enc.program.oracleCost σ.outputArity+1+1 = _
  rw [oracleCost_outputArity]

/-- The whole sampler has a checked physical wire count, including input,
literal, NAND, and primitive-output wires. -/
theorem sampleCommonOracle_wires (M : NandArithmetic.Circuit
    (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (sampleCommonOracle (k := k) M enc).wires =
      sampleInputs w keyBits known contextWidth +
      (6+(conditionalController (L := L) (k := k) (contextWidth := contextWidth)
        (tapeWidth := tapeWidth) enc).program.constants) +
      (2*M.gates+(conditionalController (L := L) (k := k) (contextWidth := contextWidth)
        (tapeWidth := tapeWidth) enc).program.gates) +
      (2*tapeWidth+k+L*enc.program.oracleWires+2) := by
  rw [(sampleCommonOracle (k := k) M enc).program.wire_count,
    sampleCommonOracle_constants,sampleCommonOracle_gates,sampleCommonOracle_oracleWires]

end NuSeal.EncodedCommonOracle
