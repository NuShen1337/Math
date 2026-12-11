import Theoretical.Machines.SAT.SATNestedFrameTMModel
import Theoretical.Machines.Core.GeneratedSATWitnessCallModel

namespace NPOracle.SATWitnessOccurrenceTM

open Turing SATQueryCertificate

noncomputable section

abbrev Stack (G : Generator) := GeneratedSATWitnessCall.Stack G ⊕ SATNestedFrameTM.Stack
abbrev Label (G : Generator) := SATNestedFrameTM.Label ⊕ (GeneratedSATWitnessCall.Label G ⊕ Bool)
abbrev Register (G : Generator) := SATNestedFrameTM.Register ⊕ GeneratedSATWitnessCall.Register G

abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => GeneratedSATWitnessCall.Alphabet G k
  | .inr k => SATNestedFrameTM.Alphabet k

abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := ∀ k : Stack G, List (Alphabet G k)

abbrev generatorInput (G : Generator) : GeneratedSATWitnessCall.Stack G := .inl (.inl G.machine.k₀)
abbrev candidateTape (G : Generator) : GeneratedSATWitnessCall.Stack G := .inl (.inr (.inl .witness))

def frameSlot (G : Generator) : SATNestedFrameTM.Stack → Stack G
  | .inl .left => .inl (generatorInput G)
  | k => .inr k

def framePhase (G : Generator) : StackPhaseLink.Phase SATNestedFrameTM.Alphabet SATNestedFrameTM.Label SATNestedFrameTM.Register
    (Alphabet G) (Label G) (Register G) where
  slot := frameSlot G
  alphabet k := by
    cases k with
    | inl k => cases k <;> first | rfl | exact G.inputBool.symm
    | inr _ => rfl
  load := Sum.elim id (fun _ => SATNestedFrameTM.machine.initialState)
  save := .inl
  label := .inl
  stop := .inr (.inr false)

def callPhase (G : Generator) : StackPhaseLink.Phase (GeneratedSATWitnessCall.Alphabet G) (GeneratedSATWitnessCall.Label G)
    (GeneratedSATWitnessCall.Register G) (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim (fun _ => (GeneratedSATWitnessCall.machine G).initialState) id
  save := .inr
  label := fun l => .inr (.inl l)
  stop := .inr (.inr true)

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (framePhase G) (SATNestedFrameTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code (callPhase G) (GeneratedSATWitnessCall.instructions G l)
  | .inr (.inr false) => .load (fun _ => .inr (GeneratedSATWitnessCall.machine G).initialState)
      (.goto fun _ => .inr (.inl (GeneratedSATWitnessCall.machine G).main))
  | .inr (.inr true) => .halt

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (GeneratedSATWitnessCall.Stack G) := (GeneratedSATWitnessCall.machine G).kFin
  letI : Fintype (GeneratedSATWitnessCall.Label G) := (GeneratedSATWitnessCall.machine G).ΛFin
  letI : Fintype (GeneratedSATWitnessCall.Register G) := (GeneratedSATWitnessCall.machine G).σFin
  { K := Stack G, Γ := Alphabet G, Λ := Label G, σ := Register G,
    k₀ := .inl (generatorInput G), k₁ := .inl (.inr ()), main := .inl SATNestedFrameTM.machine.main,
    initialState := .inl SATNestedFrameTM.machine.initialState, Γk₀Fin := G.machine.Γk₀Fin, m := instructions G }

def candidate (G : Generator) (bits : List Bool) : Tapes G
  | .inl (.inl (.inr (.inl .witness))) => bits
  | _ => []

def start (G : Generator) (word tape history witness : List Bool) : Cfg G :=
  StackPhaseLink.image (framePhase G) (candidate G witness) (SATNestedFrameTM.start word tape history)

def final (G : Generator) (value : Bool) : Cfg G :=
  ⟨none, .inr (.inr false), fun | .inl (.inr _) => [value] | _ => []⟩

def timeBound (G : Generator) (word tape history witness : Nat) : Nat :=
  SATNestedFrameTM.timeBound word tape history + GeneratedSATWitnessCall.timeBound G (4 * word + 2 * tape + history + 3) witness + 2

end

end NPOracle.SATWitnessOccurrenceTM
