import Theoretical.Transfer.ExecutablePrimeSelection
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumPrograms
import Theoretical.Recovery.EncodedExactRecoveryCodec

/-! Cross-check Appendix F and the two size tables in Appendix G. -/
set_option maxHeartbeats 2000000

namespace Audit.SizeTables

open NuSeal
open NuSeal.InnerMatrixScheme

/-- The exact key, retained-record, and ciphertext field counts. -/
theorem field_counts {s a m : Nat} (g : Compiler.EvaluatorGraph s a m)
    (N keyWidth receiverTape imageTape codeWidth responseWidth : Nat) :
    let c := Generated.config g N
    let W := CompiledPublicData.length g N
    let P := EncodedOriginalQuantumPrograms.payloadWidth g N
    let K := CompiledPublicStatement.fixedKappa g N P
    EncodedOriginalPayload.originalPublicWidth g N keyWidth =
      s + CompiledPublicData.tapeLength g N + c.n*(c.m+c.k+2)*c.bq + W*keyWidth ∧
    EncodedExactRecovery.retainedWidth g N receiverTape =
      a+s+CompiledPublicData.tapeLength g N+
        (c.n*c.m*(c.bq+2*c.n) + Nat.clog 2 (c.m.choose (c.m/2)) + 2*c.n) + W*receiverTape ∧
    P * EncodedOriginalQuantumPrograms.cipherWidth g N imageTape codeWidth responseWidth =
      P * (codeWidth + (K+W+1)*(1+imageTape) + W*(1+imageTape)*responseWidth) := by
  dsimp only
  constructor
  · rw [EncodedOriginalPayload.originalPublicWidth, EncodedOriginalPayload.publicWidth_eq]
    ring
  constructor
  · rw [EncodedExactRecovery.retainedWidth, EncodedExactRecovery.retainedTail,
      EncodedOriginalPublicGeneration.tapeWidth, EncodedOriginalPublicGeneration.keyTapeWidth_eq]
    unfold Config.residueWidth Config.rankWidth Config.h
    ring
  · unfold EncodedOriginalQuantumPrograms.cipherWidth
    unfold EncodedOriginalQuantumPrograms.knownWidth EncodedCommonOracle.Original.Resources.knownLength EncodedCommonOracle.Original.Resources.witnessLength
    unfold KE.knownCount EncodedKEEncryption.ciphertextLength KE.labelBits
      ConcreteKEExtraction.K ConcreteKEExtraction.L EncodedOriginalQuantumPrograms.payloadWidth
    ring

theorem compiler_tape {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat) :
    let p := CompiledPublicData.parameters g N
    let wc := Nat.clog 2 p.q + 2*p.n
    let wt := Nat.clog 2 (p.width+1) + 2*p.n
    CompiledPublicData.tapeLength g N =
      256*p.identityRows*p.fillerColumns*wc+(p.n/256)*wc+p.width*(wt+1) := by
  dsimp only
  unfold CompiledPublicData.tapeLength CompiledPublicData.parameters Compiler.PinnedProgram.rawTapeLength
    Compiler.PinnedProgram.wordWidth Compiler.PinnedProgram.tagWidth Compiler.publicTapeLength Compiler.Parameters.k
  ring

theorem witness_and_statement {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat) :
    let c := Generated.config g N
    let W := CompiledPublicData.length g N
    let P := EncodedOriginalQuantumPrograms.payloadWidth g N
    let K := CompiledPublicStatement.fixedKappa g N P
    W = c.k*(1+Nat.clog 2 (c.radius+1))+1 ∧
    P = (16*(N+1)+1)*(c.m+c.k+1)*c.bq ∧
    K = nextPowerOfTwo (N +
      (5+c.n*c.k+c.n)*Nat.clog 2 (c.n+c.k+c.q+c.radius+2) + W + P + 32) := by
  dsimp only
  constructor
  · rw [← CompiledPublicStatement.witnessLength_eq, KEWitnessEncoding.witnessLength_eq]
    rfl
  constructor
  · unfold EncodedOriginalQuantumPrograms.payloadWidth EncodedCommonOracle.Original.Resources.payloadLength
      OriginalAlgorithms.repeatCount Config.payloadLength
    ring
  · unfold CompiledPublicStatement.fixedKappa KEStatementEncoding.generatedKappa KEStatementEncoding.kappa
    unfold KEStatementEncoding.rawLength KEStatementEncoding.fieldCount KEStatementEncoding.entryCount
      KEStatementEncoding.fieldWidth
    rw [← Nat.add_assoc 5]
    rfl

/-- Storage slots for one binary inner secret, the encoded witness, and one
receiver tape per witness bit. -/
theorem operational_fields (c : Config) (W receiverTape : Nat) :
    Fintype.card (Fin c.m ⊕ (Fin W ⊕ (Fin W × Fin receiverTape))) =
      c.m + W*(1+receiverTape) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

def bytes (bits : Nat) := ceilDiv bits 8

/-- Bit-count lower bounds are derived from the actual compiler parameter minima. -/
theorem floors (p : Compiler.Parameters) (hN : 16 ≤ p.N) :
    let c := Config.ofCompiler p
    let layout : KEStatementEncoding.Layout := ⟨c.n,c.k,c.q,c.radius⟩
    let P := OriginalAlgorithms.repeatCount p.N * c.payloadLength
    303052892405760 ≤ bytes (c.n*c.m*c.bq) ∧
    6422528 ≤ bytes c.m ∧
    14123288431433875456 ≤ bytes (EncodedOriginalPublicGeneration.keyTapeWidth c) ∧
    86752300878520123392000 ≤ bytes (P * KEStatementEncoding.kappa layout p.N P) := by
  dsimp only
  let c := Config.ofCompiler p
  have hn : 1048576 ≤ c.n := Compiler.parameter_n_min p
  have hb : 45 ≤ c.bq := by
    have h := Compiler.parameter_b_min p
    change 45 ≤ 2*p.b+5
    omega
  have hm : 51380224 ≤ c.m := by
    change 51380224 ≤ c.n*(c.bq+4)
    exact Nat.mul_le_mul hn (by omega : 49 ≤ c.bq+4)
  have hr : 273 ≤ OriginalAlgorithms.repeatCount p.N := by
    change 273 ≤ 16*(p.N+1)+1
    omega
  have hp : 631206064125 ≤ OriginalAlgorithms.repeatCount p.N*c.payloadLength := by
    change 631206064125 ≤ OriginalAlgorithms.repeatCount p.N*((c.m+c.k+1)*c.bq)
    exact Nat.mul_le_mul hr (Nat.mul_le_mul (by omega : 51380225 ≤ c.m+c.k+1) hb)
  have hk : 2^40 ≤ KEStatementEncoding.kappa ⟨c.n,c.k,c.q,c.radius⟩ p.N
      (OriginalAlgorithms.repeatCount p.N*c.payloadLength) := by
    have hlog := Nat.clog_mono_right 2 (show 631206064125 ≤ p.N +
        KEStatementEncoding.rawLength ⟨c.n,c.k,c.q,c.radius⟩ +
        KEWitnessEncoding.witnessLength c.k c.radius +
        OriginalAlgorithms.repeatCount p.N*c.payloadLength+32 by omega)
    have h : Nat.clog 2 631206064125 = 40 := by decide
    rw [h] at hlog
    exact Nat.pow_le_pow_right (by decide) hlog
  have hbytes {a b : Nat} (h : a ≤ b) : bytes a ≤ bytes b := by
    unfold bytes ceilDiv
    exact Nat.div_le_div_right (by omega)
  refine ⟨?_, hbytes hm, ?_, ?_⟩
  · exact hbytes (Nat.mul_le_mul (Nat.mul_le_mul hn hm) hb)
  · rw [EncodedOriginalPublicGeneration.keyTapeWidth_eq]
    have hrw : 2097152 ≤ c.residueWidth := by
      unfold Config.residueWidth
      omega
    have h := Nat.mul_le_mul (Nat.mul_le_mul hn hm) hrw
    norm_num at h
    exact hbytes (by omega : 112986307451471003648 ≤ c.n*c.m*c.residueWidth+c.rankWidth)
  · exact hbytes (Nat.mul_le_mul hp hk)

/-- Recompute the first prime in the eight candidates above the strict
N=16 threshold, then use the original integer parameter formulas. -/
private def sourceRows : List Nat :=
  let N := 16
  let threshold := 16*(512*N^2)^2
  let q := (primeScan threshold (threshold+1) 8).1
  let f := ((List.range 256).find? (fun j => q^(j+1)%512 = 1)).getD 256+1
  let p : SourceParameters := ⟨N,q,f⟩
  [p.k,p.n,q,f,bitLength p.threshold,p.width,p.coefficientCount,p.radius,p.scale,
   (1+p.scale^2)*N/16,p.radius^2]

private def floorRows : List Nat :=
  let c : Config := ⟨2^20,20,1,0,0,by decide⟩
  let P := OriginalAlgorithms.repeatCount 16 * c.payloadLength
  let data := [bytes (c.n*c.m*c.bq),bytes c.m,bytes (c.n*c.m*(2*c.n)),bytes (P*2^40)]
  [P] ++ data ++ (List.zipWith (fun x unit => 100*x/unit) data [10^12,10^6,10^18,10^21])

end Audit.SizeTables

def main : IO Unit := do
  let src := Audit.SizeTables.sourceRows
  let floor := Audit.SizeTables.floorRows
  unless src == [512,131072,274877906951,64,1507374,3926,1005056,32081,24061,578931722,1029190561] do
    throw (IO.userError s!"N=16 source rows differ: {src}")
  unless floor == [631206064125,303052892405760,6422528,14123288431433875456,86752300878520123392000,
      30305,642,1412,8675] do
    throw (IO.userError s!"Size floor rows differ: {floor}")
  IO.println s!"N=16 source table: {src}"
  IO.println s!"Minimum payload, byte floors, and decimal hundredths: {floor}"
