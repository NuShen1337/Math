import Theoretical.Recovery.FinalRecoveryCircuitSelection
import Theoretical.Recovery.FinalRecoveryTM2

/-! # Combined repeated recovery and first checked output

A single fixed NAND graph runs the actual extractor/XOR/original-check circuit
on each ordinary input block and folds its computed flags with real mux gates.
The extra ordinary bit is merely a seed for NAND-synthesized constants; either
seed value gives exactly the same semantic result, including zero repetitions.
-/
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.FinalRecoveryCircuit
open Compiler CompilerSignedPayload NandArithmetic SourceEncoding SourceCircuitSemantics
open scoped BigOperators
attribute [local irreducible] recoveryCircuit commonExtractionCircuit SourceCircuitCompiler.commonCircuit

/-- Blocks are laid out in trial order; the last bit is an untrusted seed. -/
abbrev batchInputLength (R I : Nat) := R * I + 1

def blockSlot {R I : Nat} (i : Fin R) (j : Fin I) : Fin (batchInputLength R I) :=
  (finProdFinEquiv (i, j)).castSucc

def batchInput {R I : Nat} (x : Fin R → Fin I → Bool) (seed : Bool) :
    Fin (batchInputLength R I) → Bool :=
  Fin.append (fun p => x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    (fun _ : Fin 1 => seed)

@[simp] theorem batchInput_block {R I : Nat} (x : Fin R → Fin I → Bool) (seed : Bool)
    (i : Fin R) : batchInput x seed ∘ blockSlot i = x i := by
  funext j
  simp only [batchInput, blockSlot, Function.comp_apply, Fin.castSucc, Fin.append_left,
    Equiv.symm_apply_apply]

/-- Fully concrete final-recovery graph in every block, followed by real selection. -/
def batchCircuit {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N R : Nat) :
    Circuit (batchInputLength R (inputLength g N (sourceDescriptionLength r d t B)))
      (SourceEncoding.bitLength r d B + 1) :=
  firstPacketCircuit (Fin.last _) (fun i : Fin R =>
    (recoveryCircuit (t := t) g N).relabel (blockSlot i))

theorem batchCircuit_eval {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N R : Nat)
    (x : Fin R → Fin (inputLength g N (sourceDescriptionLength r d t B)) → Bool) (seed : Bool) :
    (batchCircuit (t := t) g N R).eval (batchInput x seed) =
      firstPackets (List.ofFn (fun i => (recoveryCircuit (t := t) g N).eval (x i))) := by
  simp only [batchCircuit, firstPacketCircuit_eval, Circuit.eval_relabel, batchInput_block]

/-- All extraction/check gates are paid once per trial; mux gates are linear. -/
theorem batchCircuit_gates {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N R : Nat) :
    (batchCircuit (t := t) g N R).gates =
      R * ((recoveryCircuit (t := t) g N).gates + 8 * (SourceEncoding.bitLength r d B + 1)) + 3 := by
  simp only [batchCircuit, firstPacketCircuit_gates, Circuit.gates_relabel,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

abbrev RecoveryTrial {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :=
  (Fin s → Bool) × CompiledPublicData.Tape g N × CompiledPublicData.Witness g N × BinaryWord a

def maskedCandidate {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (trial : RecoveryTrial g N) : Fin a → Bool :=
  fun i => bitToBool ((CompiledSourceRecovery.extract g N trial.1 trial.2.1 trial.2.2.1 + trial.2.2.2) i)

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)

def originalCheck (source : SourcePaddingCircuit.originalInstance N)
    (x : Fin (SourcePaddingCircuit.originalLength N hN) → Bool) : Bool :=
  finalSourceCheck (z := (generatedSourceParameters N hN).width - 2*N^2)
    (generatedSourceParameters N hN) (SourcePaddingCircuit.matrix source)
    (decode (generatedSourceParameters N hN).radius (toBinaryWord x))

def trialInput (source : SourcePaddingCircuit.originalInstance N) (trial : RecoveryTrial g N) :=
  inputBits g N _ trial.2.1 trial.2.2.1 (fun i => bitToBool (trial.2.2.2 i))
    (sourceDescription (d := 256) (generatedSourceParameters N hN).radius
      (generatedSourceParameters N hN).scale (SourcePaddingCircuit.matrix source))

theorem recoveryCircuit_checked (source : SourcePaddingCircuit.originalInstance N)
    (trial : RecoveryTrial g N) :
    (recoveryCircuit (r := N ^ 2) (d := 256) (t := N ^ 2) g N).eval
      (trialInput hN g source trial) =
      packet (maskedCandidate g N trial) (originalCheck hN source (maskedCandidate g N trial)) := by
  unfold trialInput
  rw [recoveryCircuit_original_eval (z := (generatedSourceParameters N hN).width - 2*N^2)
    N hN g trial.1 trial.2.1 trial.2.2.1 trial.2.2.2
      (SourcePaddingCircuit.matrix source) (SourcePaddingCircuit.matrix_binary source)]
  unfold packet originalCheck maskedCandidate
  rw [toBinaryWord_bitToBool (CompiledSourceRecovery.extract g N trial.1 trial.2.1 trial.2.2.1 + trial.2.2.2)]


/-- The actual combined NAND output is exactly the optional first candidate
passing the original finalSourceCheck, on all trials with no Good assumption. -/
theorem batchCircuit_original (R : Nat) (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → RecoveryTrial g N) (seed : Bool) :
    (batchCircuit (r := N ^ 2) (d := 256) (t := N ^ 2) g N R).eval
      (batchInput (fun i => trialInput hN g source (trials i)) seed) =
      optionPacket (VerifiedSearch.first (originalCheck hN source)
        (List.ofFn (fun i => maskedCandidate g N (trials i)))) := by
  rw [batchCircuit_eval]
  simp only [recoveryCircuit_checked]
  simpa only [List.map_ofFn, Function.comp_def] using
    firstPackets_checked (originalCheck hN source) (List.ofFn (fun i => maskedCandidate g N (trials i)))

/-- Reading the emitted presence/candidate bundle introduces no selection oracle. -/
theorem batchCircuit_decoded (R : Nat) (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → RecoveryTrial g N) (seed : Bool) :
    packetDecode ((batchCircuit (r := N ^ 2) (d := 256) (t := N ^ 2) g N R).eval
      (batchInput (fun i => trialInput hN g source (trials i)) seed)) =
      VerifiedSearch.first (originalCheck hN source)
        (List.ofFn (fun i => maskedCandidate g N (trials i))) := by
  rw [batchCircuit_original, packetDecode_optionPacket]

end NuSeal.FinalRecoveryCircuit
