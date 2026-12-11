import Theoretical.Machines.SAT.PaddedSATWitnessTMModel
import Theoretical.Hierarchy.Advice.ThreeBlockTimeModel

namespace NPOracle.TodaExistential.Timed.SATPorts

open Turing Polynomial PaddedSATWitnessTM

noncomputable section

/-- Two spare input ports give the four-port convention. The result
port receives a singleton even when the raw decoder rejects. -/
abbrev Slot := Fin 3 ⊕ Stack
abbrev Symbols : Slot → Type
  | .inl _ => Bool
  | .inr k => Alphabet k
abbrev Lbl := Option Label
abbrev Reg := Register × Bool
abbrev Stmt := TM2.Stmt Symbols Lbl Reg

def port : Fin 4 → Slot
  | 0 => .inr query
  | 1 => .inr (.inl .witness)
  | 2 => .inl 1
  | _ => .inl 2

def phase : StackPhaseLink.Phase Alphabet Label Register Symbols Lbl Reg where
  slot := .inr
  alphabet _ := rfl
  load := Prod.fst
  save r := (r,false)
  label := some
  stop := none

def program : Lbl → Stmt
  | some l => StackPhaseLink.code phase (instructions l)
  | none => .peek (.inr results) (fun r x => (r.1,x.getD false))
      (.push (.inl 0) Prod.snd .halt)

def wrapper : FinTM2 where
  K := Slot
  k₀ := .inr query
  k₁ := .inl 0
  Γ := Symbols
  Λ := Lbl
  main := some machine.main
  σ := Reg
  initialState := (machine.initialState,false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

def bank (w a b c : List Bool) : (i : Slot) → List (Symbols i)
  | .inl 0 => []
  | .inl 1 => b
  | .inl _ => c
  | .inr k => (start w a).stk k

def verifier : ThreeBlockTime.Verifier where
  tm := wrapper
  port := port
  distinct := by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | cases h
  binary i := by fin_cases i <;> rfl
  output := rfl
  load := bank
  reads := by intro w a b c i; fin_cases i <;> rfl
  blank := by
    intro w a b c k h
    rcases k with i | (k | (k | k))
    · fin_cases i <;> first | rfl | exact False.elim (h ⟨2,rfl⟩) | exact False.elim (h ⟨3,rfl⟩)
    · cases k <;> first | rfl | exact False.elim (h ⟨1,rfl⟩)
    · cases k <;> first | rfl | exact False.elim (h ⟨0,rfl⟩)
    · rfl

def clock : Polynomial Nat := 4 * X + 7 + (32*(3*X+5)^2 + 6*X + 5) + 1

end

end NPOracle.TodaExistential.Timed.SATPorts
