import Theoretical.Machines.BitOracle.BitValueOracleTimeModel
import Theoretical.Machines.Core.RawNatCompareTMModel
import Theoretical.Rank.RankInstanceTMModel
import Theoretical.Machines.Core.StackPhaseLink
import Theoretical.Machines.Core.StackSnapshotTMModel
import Theoretical.Machines.Core.StackClearTMModel
import Theoretical.Machines.Core.StackRunSizeModel

namespace NPOracle.ActualRankValueQueryTM

open Turing

noncomputable section

inductive Stack where
  | archive | archiveScratch
  | work (slot : RankInstanceTM.Stack)
  | reply | low (right : Bool) | answer
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .work slot => RankInstanceTM.Alphabet slot
  | _ => Bool

def threshold : Stack := .work (.compiler .source)

def archiveSlots : List Unit := [()]

noncomputable def garbage : List Stack := (Finset.univ.erase Stack.answer).toList

inductive Label where
  | copy (slot : StackSnapshotTM.Label archiveSlots)
  | compileStart | compile (label : RankInstanceTM.Label)
  | ask | compare (label : RawNatCompareTM.Label)
  | record | erase (slot : StackClearTM.Label garbage) | finish
  deriving DecidableEq, Fintype

abbrev Saved := StackSnapshotTM.Register (fun _ : Unit => Bool)

structure Register where
  copied : Saved := none
  compiler : RankInstanceTM.Register := RankInstanceTM.clear
  compare : RawNatCompareTM.Register := {}
  cleaning : Bool := false
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := ∀ k, List (Alphabet k)

def snapshotSlot : StackSnapshotTM.Stack Unit → Stack
  | .source _ => .archive
  | .scratch _ => .archiveScratch
  | .target _ => threshold

def snapshotPhase : StackPhaseLink.Phase (StackSnapshotTM.Alphabet (fun _ : Unit => Bool))
    (StackSnapshotTM.Label archiveSlots) Saved Alphabet Label Register where
  slot := snapshotSlot
  alphabet k := by cases k <;> rfl
  load := Register.copied
  save copied := {copied}
  label := .copy
  stop := .compileStart

def compilerPhase : StackPhaseLink.Phase RankInstanceTM.Alphabet RankInstanceTM.Label
    RankInstanceTM.Register Alphabet Label Register where
  slot := .work
  alphabet := fun _ => rfl
  load := Register.compiler
  save compiler := {compiler}
  label := .compile
  stop := .ask

def compareSlot : RawNatCompareTM.Stack → Stack
  | .input false => threshold
  | .input true => .reply
  | .digit right => .low right

def comparePhase : StackPhaseLink.Phase RawNatCompareTM.Alphabet RawNatCompareTM.Label
    RawNatCompareTM.Register Alphabet Label Register where
  slot := compareSlot
  alphabet k := by cases k <;> rename_i b <;> cases b <;> rfl
  load := Register.compare
  save compare := {compare}
  label := .compare
  stop := .record

noncomputable def clearPhase : StackPhaseLink.Phase Alphabet (StackClearTM.Label garbage) Bool
    Alphabet Label Register where
  slot := id
  alphabet := fun _ => rfl
  load := Register.cleaning
  save cleaning := {cleaning}
  label := .erase
  stop := .finish

noncomputable def instructions : Label → Code
  | .copy label => StackPhaseLink.code snapshotPhase (StackSnapshotTM.instructions archiveSlots label)
  | .compileStart => .load (fun _ => {}) (.goto fun _ => .compile RankInstanceTM.machine.main)
  | .compile label => StackPhaseLink.code compilerPhase (RankInstanceTM.instructions label)
  | .ask => .halt
  | .compare label => StackPhaseLink.code comparePhase (RawNatCompareTM.instructions label)
  | .record => .push .answer (fun r => r.compare.le)
      (.load (fun _ => {}) (.goto fun _ => .erase 0))
  | .erase label => StackPhaseLink.code clearPhase (StackClearTM.instructions garbage label)
  | .finish => .halt

def calls : Label → Bool | .ask => true | _ => false

def resume (_ : Label) : Code := .load (fun _ => {}) (.goto fun _ => .compare (.reverse false))

noncomputable def machine : BitValueOracleTime.Machine where
  K := Stack
  k₀ := .archive
  k₁ := .answer
  Γ := Alphabet
  Λ := Label
  main := .copy (0,false)
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := .archive
  queryAlphabet := Equiv.refl Bool
  replyStack := .reply
  replyAlphabet := Equiv.refl Bool
  calls := calls
  resume := resume

def outputTapes (b : Bool) : Tapes := fun | .answer => [b] | _ => []

def final (b : Bool) : Cfg := ⟨none, {}, outputTapes b⟩

def compileClock (n : Nat) : Nat := 80*(n+1)^3

def clockAt (push count n : Nat) : Nat :=
  (2*(n+1)+1) + 1 + compileClock n + 1 + RawNatCompareTM.timeBound n n + 1 +
    (count*(n + compileClock n * push + 2)+1) + 1

noncomputable def clock := clockAt (StackRunSize.machineBound RankInstanceTM.machine) garbage.length

end

end NPOracle.ActualRankValueQueryTM
