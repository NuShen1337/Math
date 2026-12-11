import Theoretical.Compiler.CompilerCompTM2Statement
import Theoretical.Source.CountVerifierTM2

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # The final public test constructs its own exact Comp statement

The only inputs are the descriptor, original compiler tape, and complete sample
table. One real Comp graph emits the full padded statement; the actual count
and verifier graph follows it. No formatted matrix or xi is supplied for free.
This stage remains after the H/query sampling controller.
-/
noncomputable section
namespace NuSeal.ConstructedPublicTestCircuit
open Compiler CompilerCompCircuit CompilerCompAssembly NandArithmetic

variable {s a m : Nat} (g : EvaluatorGraph s a m) (N payload n : Nat)

abbrev layout := CompiledPublicStatement.fixedLayout g N
abbrev tableLength := CountVerifierCircuit.sampleInputs (layout g N) n
abbrev inputLength := commonInputLength g N + tableLength g N n
abbrev Table := CountVerifierCircuit.Samples (layout g N) n

def compSlot (i : Fin (commonInputLength g N)) : Fin (inputLength g N n) :=
  i.castAdd (tableLength g N n)
def tableSlot (i : Fin (tableLength g N n)) : Fin (inputLength g N n) :=
  i.natAdd (commonInputLength g N)

def rawInputs (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (samples : Table g N n) : Fin (inputLength g N n) → Bool :=
  Fin.append (Fin.append code tape) (CountExtractorCircuit.flatten samples)

def circuit (hn : 0 < n) : Circuit (inputLength g N n) 1 :=
  (((statementCircuit g N payload).relabel (compSlot g N n)).fanout
    (Circuit.select (tableSlot g N n))).comp
    (CountVerifierCircuit.circuit (layout g N)
      (CompiledPublicStatement.fixedKappa g N payload) n hn)

theorem circuit_rawInputs_eval (hn : 0 < n) (code : Fin s → Bool)
    (tape : CompiledPublicData.Tape g N) (samples : Table g N n) :
    (circuit g N payload n hn).eval (rawInputs g N n code tape samples) 0 =
      CompiledPublicData.verify g N code tape (countExtractor samples) := by
  rw [circuit, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_relabel, Circuit.eval_select]
  have hc : rawInputs g N n code tape samples ∘ compSlot g N n = Fin.append code tape := by
    funext i
    simp [rawInputs, compSlot]
  have ht : rawInputs g N n code tape samples ∘ tableSlot g N n =
      CountExtractorCircuit.flatten samples := by
    funext i
    simp [rawInputs, tableSlot]
  rw [hc, ht, statementCircuit_eval]
  exact (CountVerifierCircuit.circuit_rawInputs_eval (layout g N) hn
    (CompiledPublicStatement.statement g N payload code tape) samples).trans
      (CompiledPublicStatement.rawVerify_eq g N payload code tape (countExtractor samples))

theorem circuit_gates (hn : 0 < n) :
    (circuit g N payload n hn).gates = (statementCircuit g N payload).gates +
      (CountVerifierCircuit.circuit (layout g N)
        (CompiledPublicStatement.fixedKappa g N payload) n hn).gates := by
  simp only [circuit, Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_relabel,
    Circuit.gates_select, Nat.add_zero]

/-- Every original descriptor/tape/table has a literal raw Boolean machine run. -/
theorem raw_run (hn : 0 < n) (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (samples : Table g N n) :
    let c := circuit g N payload n hn
    NandTM2Framing.run (NandTM2Framing.header (inputLength g N n))
      (NandTM2Framing.suffix c) (NandTM2Framing.totalClock c)
      (Turing.initList (NandTM2Framing.circuitMachine c)
        (List.ofFn (rawInputs g N n code tape samples))) =
      some (Turing.haltList (NandTM2Framing.circuitMachine c)
        [CompiledPublicData.verify g N code tape (countExtractor samples)]) := by
  dsimp only
  have h := NandTM2Framing.circuit_run (circuit g N payload n hn)
    (rawInputs g N n code tape samples)
  have ho : List.ofFn ((circuit g N payload n hn).eval (rawInputs g N n code tape samples)) =
      [CompiledPublicData.verify g N code tape (countExtractor samples)] := by
    simp only [List.ofFn_succ, List.ofFn_zero, circuit_rawInputs_eval]
  rw [ho] at h
  exact h

end NuSeal.ConstructedPublicTestCircuit
