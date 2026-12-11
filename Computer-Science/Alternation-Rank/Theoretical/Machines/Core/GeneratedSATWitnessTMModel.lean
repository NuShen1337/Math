import Theoretical.Machines.SAT.PaddedSATWitnessTMModel
import Theoretical.Machines.SAT.RawSATBatchModel

namespace NPOracle.GeneratedSATWitnessTM

open Turing SATQueryCertificate Polynomial

abbrev Stack (G : Generator) := G.machine.K ⊕ PaddedSATWitnessTM.Stack
abbrev Label (G : Generator) := G.machine.Λ ⊕ (PaddedSATWitnessTM.Label ⊕ Bool)
abbrev Register (G : Generator) := G.machine.σ ⊕ PaddedSATWitnessTM.Register

abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => G.machine.Γ k
  | .inr k => PaddedSATWitnessTM.Alphabet k

abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := ∀ k : Stack G, List (Alphabet G k)

def generatePhase (G : Generator) : StackPhaseLink.Phase G.machine.Γ G.machine.Λ G.machine.σ
    (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => G.machine.initialState)
  save := .inl
  label := .inl
  stop := .inr (.inr false)

def verifySlot (G : Generator) : PaddedSATWitnessTM.Stack → Stack G
  | .inr (.prepare .query) => .inl G.machine.k₁
  | k => .inr k

def verifyPhase (G : Generator) : StackPhaseLink.Phase PaddedSATWitnessTM.Alphabet PaddedSATWitnessTM.Label
    PaddedSATWitnessTM.Register (Alphabet G) (Label G) (Register G) where
  slot := verifySlot G
  alphabet k := by
    cases k with
    | inl _ => rfl
    | inr k => cases k with
      | prepare k => cases k <;> first | rfl | exact G.outputBool.symm
      | evaluate _ => rfl
  load := Sum.elim (fun _ => PaddedSATWitnessTM.machine.initialState) id
  save := .inr
  label := fun l => .inr (.inl l)
  stop := .inr (.inr true)

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (generatePhase G) (G.machine.m l)
  | .inr (.inl l) => StackPhaseLink.code (verifyPhase G) (PaddedSATWitnessTM.instructions l)
  | .inr (.inr false) => .load (fun _ => .inr PaddedSATWitnessTM.machine.initialState)
      (.goto fun _ => .inr (.inl PaddedSATWitnessTM.machine.main))
  | .inr (.inr true) => .halt

def machine (G : Generator) : FinTM2 :=
  letI := G.machine.kFin
  letI := G.machine.ΛFin
  letI := G.machine.σFin
  { K := Stack G, Γ := Alphabet G, Λ := Label G, σ := Register G,
    k₀ := .inl G.machine.k₀, k₁ := .inr PaddedSATWitnessTM.results, main := .inl G.machine.main,
    initialState := .inl G.machine.initialState, Γk₀Fin := G.machine.Γk₀Fin, m := instructions G }

def paddedTape (G : Generator) (witness : List Bool) : Tapes G
  | .inr (.inl .witness) => witness
  | _ => []

noncomputable def start (G : Generator) (input witness : List Bool) : Cfg G :=
  StackPhaseLink.image (generatePhase G) (paddedTape G witness)
    (initList G.machine (cast (congrArg List G.inputBool.symm) input))

noncomputable def clock (G : Generator) : Polynomial Nat :=
  let width := G.queryClock
  G.clock + C 32 * (C 3 * width + C 5) ^ 2 + C 10 * width + C 14

end NPOracle.GeneratedSATWitnessTM
