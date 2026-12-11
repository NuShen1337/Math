import Theoretical.Machines.Core.GeneratedSATWitnessTMModel
import Theoretical.Machines.Core.StackClearTMModel
import Theoretical.Machines.Core.StackRunSizeModel

namespace NPOracle.GeneratedSATWitnessCall

open Turing SATQueryCertificate

noncomputable section

abbrev Inner := GeneratedSATWitnessTM.Stack
abbrev Stack (G : Generator) := Inner G ⊕ Unit

def clearSlots (G : Generator) : List (Inner G) :=
  letI : Fintype (Inner G) := (GeneratedSATWitnessTM.machine G).kFin
  Finset.univ.toList

abbrev Label (G : Generator) := GeneratedSATWitnessTM.Label G ⊕ (StackClearTM.Label (clearSlots G) ⊕ Bool)
abbrev Register (G : Generator) := GeneratedSATWitnessTM.Register G ⊕ Bool

abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => GeneratedSATWitnessTM.Alphabet G k
  | .inr _ => Bool

abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := ∀ k : Stack G, List (Alphabet G k)

def verifyPhase (G : Generator) : StackPhaseLink.Phase (GeneratedSATWitnessTM.Alphabet G) (GeneratedSATWitnessTM.Label G)
    (GeneratedSATWitnessTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => (GeneratedSATWitnessTM.machine G).initialState)
  save := .inl
  label := .inl
  stop := .inr (.inr false)

def clearPhase (G : Generator) : StackPhaseLink.Phase (GeneratedSATWitnessTM.Alphabet G) (StackClearTM.Label (clearSlots G))
    Bool (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim (fun _ => false) id
  save := .inr
  label := fun l => .inr (.inl l)
  stop := .inr (.inr true)

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (verifyPhase G) (GeneratedSATWitnessTM.instructions G l)
  | .inr (.inl l) => StackPhaseLink.code (clearPhase G) (StackClearTM.instructions (clearSlots G) l)
  | .inr (.inr false) => .peek (.inl (.inr PaddedSATWitnessTM.results)) (fun _ b => .inr (b.getD false))
      (.push (.inr ()) (clearPhase G).load (.load (fun _ => .inr false) (.goto fun _ => .inr (.inl 0))))
  | .inr (.inr true) => .halt

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (Inner G) := (GeneratedSATWitnessTM.machine G).kFin
  letI : Fintype (GeneratedSATWitnessTM.Label G) := (GeneratedSATWitnessTM.machine G).ΛFin
  letI : Fintype (GeneratedSATWitnessTM.Register G) := (GeneratedSATWitnessTM.machine G).σFin
  { K := Stack G, Γ := Alphabet G, Λ := Label G, σ := Register G,
    k₀ := .inl (.inl G.machine.k₀), k₁ := .inr (), main := .inl (.inl G.machine.main),
    initialState := .inl (.inl G.machine.initialState), Γk₀Fin := G.machine.Γk₀Fin, m := instructions G }

def blank (G : Generator) : Tapes G := fun _ => []
def reply (G : Generator) (value : Bool) : Tapes G := fun | .inr _ => [value] | .inl _ => []

def start (G : Generator) (input candidate : List Bool) : Cfg G :=
  StackPhaseLink.image (verifyPhase G) (blank G) (GeneratedSATWitnessTM.start G input candidate)

def final (G : Generator) (value : Bool) : Cfg G := ⟨none, .inr false, reply G value⟩

def workBound (G : Generator) (inputWidth witnessWidth : Nat) : Nat :=
  inputWidth + witnessWidth + (GeneratedSATWitnessTM.clock G).eval inputWidth *
    StackRunSize.machineBound (GeneratedSATWitnessTM.machine G)

def timeBound (G : Generator) (inputWidth witnessWidth : Nat) : Nat :=
  (GeneratedSATWitnessTM.clock G).eval inputWidth + (clearSlots G).length * (workBound G inputWidth witnessWidth + 1) + 3

end

end NPOracle.GeneratedSATWitnessCall
