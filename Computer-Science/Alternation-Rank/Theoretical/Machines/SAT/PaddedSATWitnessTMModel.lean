import Theoretical.Machines.SAT.SATWitnessVerificationTMModel

namespace NPOracle.PaddedSATWitnessTM

open Turing

inductive Scratch where
  | witness | markers | reverse
  deriving DecidableEq

instance : Fintype Scratch := Fintype.ofList [.witness, .markers, .reverse]
  (by intro k; cases k <;> simp)

inductive Prefix where
  | width | restoreQuery | takeWitness | restoreWitness | launch | finish
  deriving DecidableEq

instance : Fintype Prefix := Fintype.ofList [.width, .restoreQuery, .takeWitness, .restoreWitness, .launch, .finish]
  (by intro l; cases l <;> simp)

abbrev Stack := Scratch ⊕ SATWitnessVerificationTM.Stack
abbrev Label := Prefix ⊕ SATWitnessVerificationTM.Label
abbrev Register := Option Bool ⊕ SATWitnessVerificationTM.Register

abbrev Alphabet : Stack → Type
  | .inl _ => Bool
  | .inr k => SATWitnessVerificationTM.Alphabet k

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Tapes := ∀ k : Stack, List (Alphabet k)

abbrev query : Stack := .inr (.prepare .query)
abbrev selected : Stack := .inr (.prepare .witness)
abbrev results : Stack := .inr (.evaluate .results)

def verifier : StackPhaseLink.Phase SATWitnessVerificationTM.Alphabet SATWitnessVerificationTM.Label
    SATWitnessVerificationTM.Register Alphabet Label Register where
  slot := .inr
  alphabet _ := rfl
  load := Sum.elim (fun _ => .inl {}) id
  save := .inr
  label := .inr
  stop := .inl .finish

def jump (l : Prefix) : Code := .load (fun _ => .inl none) (.goto fun _ => .inl l)
def storeBit (_ : Register) (b : Option Bool) : Register := .inl b
def readBit : Register → Option Bool := Sum.elim id (fun _ => none)
def reject : Code := .load (fun _ => .inl none) .halt

def instructions : Label → Code
  | .inl .width => .pop query storeBit
      (.branch (fun r => readBit r == some true)
        (.push (.inl .markers) (fun _ => true) (.push (.inl .reverse) (fun _ => true) (jump .width)))
        (.branch (fun r => readBit r == some false)
          (.push (.inl .reverse) (fun _ => false) (jump .restoreQuery)) reject))
  | .inl .restoreQuery => .pop (.inl .reverse) storeBit
      (.branch (fun r => (readBit r).isSome) (.push query (fun r => (readBit r).getD false) (jump .restoreQuery))
        (jump .takeWitness))
  | .inl .takeWitness => .pop (.inl .markers) storeBit
      (.branch (fun r => (readBit r).isSome)
        (.pop (.inl .witness) storeBit
          (.branch (fun r => (readBit r).isSome)
            (.push (.inl .reverse) (fun r => (readBit r).getD false) (jump .takeWitness)) reject))
        (jump .restoreWitness))
  | .inl .restoreWitness => .pop (.inl .reverse) storeBit
      (.branch (fun r => (readBit r).isSome) (.push selected (fun r => (readBit r).getD false) (jump .restoreWitness))
        (jump .launch))
  | .inl .launch => .load (fun _ => .inr SATWitnessVerificationTM.machine.initialState)
      (.goto fun _ => .inr SATWitnessVerificationTM.machine.main)
  | .inl .finish => .halt
  | .inr l => StackPhaseLink.code verifier (SATWitnessVerificationTM.instructions l)

def machine : FinTM2 where
  K := Stack
  k₀ := query
  k₁ := results
  Γ := Alphabet
  Λ := Label
  main := .inl .width
  σ := Register
  initialState := .inl none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Work where
  word : List Bool := []
  padded : List Bool := []
  markers : List Bool := []
  reversed : List Bool := []
  candidate : List Bool := []

def tapes (w : Work) : Tapes
  | .inl .witness => w.padded
  | .inl .markers => w.markers
  | .inl .reverse => w.reversed
  | .inr (.prepare .query) => w.word
  | .inr (.prepare .witness) => w.candidate
  | _ => []

def ready (l : Prefix) (w : Work) : Cfg := ⟨some (.inl l), .inl none, tapes w⟩
def start (word padded : List Bool) : Cfg := ready .width { word := word, padded := padded }

def timeBound (size : Nat) := 4 * size + 7 + SATWitnessVerificationTM.timeBound size

end NPOracle.PaddedSATWitnessTM
