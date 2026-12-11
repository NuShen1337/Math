import Theoretical.Machines.SAT.SATWitnessVerificationTMModel
import Theoretical.Machines.Core.FixedWidthCounterTMModel
import Theoretical.Machines.Core.StackSnapshotTMModel
import Theoretical.Machines.Core.StackClearTMModel
import Theoretical.Machines.Core.StackRunSizeModel

namespace NPOracle.SATExhaustiveTM

open Turing

noncomputable section

abbrev VerifierStack := SATWitnessVerificationTM.Stack
abbrev VerifierAlphabet := SATWitnessVerificationTM.Alphabet
abbrev BitsBank := StackSnapshotTM.Bank (fun _ : Bool => Bool)

def copySlots : List Bool := [false,true]
def clearSlots : List VerifierStack := Finset.univ.toList

inductive Stack where
  | archive (witness : Bool) | scratch (witness : Bool) | widthScratch | carry
  | checker (k : VerifierStack) | answer
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .archive _ | .scratch _ | .widthScratch | .answer => Bool
  | .carry => Unit
  | .checker k => VerifierAlphabet k

inductive Label where
  | width | restore | snapshot (l : StackSnapshotTM.Label copySlots) | startCheck
  | check (l : SATWitnessVerificationTM.Label) | outcome
  | clear (l : StackClearTM.Label clearSlots) | startCounter
  | increment (l : FixedWidthCounterTM.Label) | afterCounter
  deriving DecidableEq, Fintype

inductive Register where
  | control (bit : Option Bool)
  | snapshot (r : StackSnapshotTM.Register (fun _ : Bool => Bool))
  | check (r : SATWitnessVerificationTM.Register)
  | clear (r : Bool)
  | counter (r : Option Bool)
  deriving Fintype

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Tapes := ∀ k : Stack, List (Alphabet k)

def snapshotSlot : StackSnapshotTM.Stack Bool → Stack
  | .source k => .archive k
  | .scratch k => .scratch k
  | .target false => .checker (.prepare .query)
  | .target true => .checker (.prepare .witness)

def snapshotPhase : StackPhaseLink.Phase (StackSnapshotTM.Alphabet (fun _ : Bool => Bool))
    (StackSnapshotTM.Label copySlots) (StackSnapshotTM.Register (fun _ : Bool => Bool))
    Alphabet Label Register where
  slot := snapshotSlot
  alphabet k := by cases k with | target b => cases b <;> rfl | _ => rfl
  load := fun | .snapshot r => r | _ => none
  save := .snapshot
  label := .snapshot
  stop := .startCheck

def checkPhase : StackPhaseLink.Phase VerifierAlphabet SATWitnessVerificationTM.Label SATWitnessVerificationTM.Register
    Alphabet Label Register where
  slot := .checker
  alphabet _ := rfl
  load := fun | .check r => r | _ => SATWitnessVerificationTM.machine.initialState
  save := .check
  label := .check
  stop := .outcome

def clearPhase : StackPhaseLink.Phase VerifierAlphabet (StackClearTM.Label clearSlots) Bool
    Alphabet Label Register where
  slot := .checker
  alphabet _ := rfl
  load := fun | .clear r => r | _ => false
  save := .clear
  label := .clear
  stop := .startCounter

def counterSlot : FixedWidthCounterTM.Stack → Stack
  | .digits => .archive true
  | .carry => .carry

def counterPhase : StackPhaseLink.Phase FixedWidthCounterTM.Alphabet FixedWidthCounterTM.Label (Option Bool)
    Alphabet Label Register where
  slot := counterSlot
  alphabet k := by cases k <;> rfl
  load := fun | .counter r => r | _ => none
  save := .counter
  label := .increment
  stop := .afterCounter

def jump (r : Register) (l : Label) : Code := .load (fun _ => r) (.goto fun _ => l)

def readBit : Register → Option Bool
  | .control b => b
  | _ => none

def finish (b : Bool) : Code :=
  .push .answer (fun _ => b) (.load (fun _ => .control none) .halt)

def instructions : Label → Code
  | .width => .pop (.archive false) (fun _ b => .control b)
      (.branch (fun r => readBit r == some true)
        (.push .widthScratch (fun _ => true) (.push (.archive true) (fun _ => false) (jump (.control none) .width)))
        (.branch (fun r => readBit r == some false)
          (.push .widthScratch (fun _ => false) (jump (.control none) .restore)) (finish false)))
  | .restore => .pop .widthScratch (fun _ b => .control b)
      (.branch (fun r => (readBit r).isSome)
        (.push (.archive false) (fun r => (readBit r).getD false) (jump (.control none) .restore))
        (jump (.snapshot none) (.snapshot (0,false))))
  | .snapshot l => StackPhaseLink.code snapshotPhase (StackSnapshotTM.instructions copySlots l)
  | .startCheck => jump (.check SATWitnessVerificationTM.machine.initialState) (.check SATWitnessVerificationTM.machine.main)
  | .check l => StackPhaseLink.code checkPhase (SATWitnessVerificationTM.instructions l)
  | .outcome => .peek (.checker (.evaluate .results)) (fun _ b => .control b)
      (.branch (fun r => readBit r == some true) (finish true)
        (.branch (fun r => readBit r == some false) (jump (.clear false) (.clear 0)) (finish false)))
  | .clear l => StackPhaseLink.code clearPhase (StackClearTM.instructions clearSlots l)
  | .startCounter => jump (.counter none) (.increment .increment)
  | .increment l => StackPhaseLink.code counterPhase (FixedWidthCounterTM.instructions l)
  | .afterCounter => .branch (fun r => counterPhase.load r == some true)
      (jump (.snapshot none) (.snapshot (0,false))) (finish false)

def machine : FinTM2 where
  K := Stack
  k₀ := .archive false
  k₁ := .answer
  Γ := Alphabet
  Λ := Label
  main := .width
  σ := Register
  initialState := .control none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def saved (word bits : List Bool) : Tapes
  | .archive false => word
  | .archive true => bits
  | _ => []

def ready (word bits : List Bool) : Cfg := ⟨some (.snapshot (0,false)),.snapshot none,saved word bits⟩

def done (b : Bool) (tapes : Tapes) : Cfg := ⟨none,.control none,Function.update tapes .answer [b]⟩

def checkTapeBound (length : Nat) : Nat :=
  length + SATWitnessVerificationTM.timeBound length * StackRunSize.machineBound SATWitnessVerificationTM.machine

def cycleTime (length : Nat) : Nat :=
  10*length + SATWitnessVerificationTM.timeBound length + (clearSlots.length*(checkTapeBound length+1)+1) + 20

def timeBound (length : Nat) : Nat := 2*length+3 + 2^length * cycleTime length

end

end NPOracle.SATExhaustiveTM
