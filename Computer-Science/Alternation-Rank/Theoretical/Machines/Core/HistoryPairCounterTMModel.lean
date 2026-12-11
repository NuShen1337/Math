import Theoretical.Machines.Core.FixedWidthCounterTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.HistoryPairCounterTM

open Turing

inductive Stack where
  | left | right | carry
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.left,.right,.carry] (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .carry => Unit
  | _ => Bool

abbrev Label := (Bool × FixedWidthCounterTM.Label) ⊕ Option Bool
abbrev Register := Option Bool
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def digit (right : Bool) : Stack := if right then .right else .left

def placeCounter (right : Bool) : FixedWidthCounterTM.Stack → Stack
  | .digits => digit right
  | .carry => .carry

def phase (right : Bool) : StackPhaseLink.Phase FixedWidthCounterTM.Alphabet FixedWidthCounterTM.Label
    (Option Bool) Alphabet Label Register where
  slot := placeCounter right
  alphabet k := by cases right <;> cases k <;> rfl
  load := id
  save := id
  label l := .inl (right,l)
  stop := .inr (some right)

def instructions : Label → Code
  | .inl (right,l) => StackPhaseLink.code (phase right) (FixedWidthCounterTM.instructions l)
  | .inr (some true) => .branch Option.isSome .halt (.goto fun _ => .inr none)
  | .inr (some false) => .halt
  | .inr none => .pop .carry (fun _ u => some u.isSome)
    (.branch (· == some true)
      (.push .right (fun _ => false) (.load (fun _ => none) (.goto fun _ => .inr none)))
      (.load (fun _ => none) (.goto fun _ => .inl (false,.increment))))

def machine : FinTM2 where
  K := Stack
  k₀ := .left
  k₁ := .left
  Γ := Alphabet
  Λ := Label
  main := .inl (true,.increment)
  σ := Register
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def config (l : Option Label) (r : Register) (p q : List Bool) (carry : List Unit) : Cfg :=
  ⟨l,r,fun | .left => p | .right => q | .carry => carry⟩

def start (p q : List Bool) : Cfg := config (some (.inl (true,.increment))) none p q []

def next (p q : List Bool) : Option (List Bool × List Bool) :=
  match FixedWidthCounterTM.next q with
  | some z => some (p,z)
  | none => (FixedWidthCounterTM.next p).map fun z => (z,List.replicate q.length false)

def final (p q : List Bool) : Cfg :=
  match next p q with
  | some (a,b) => config none (some true) a b []
  | none => config none none [] (List.replicate q.length false) (List.replicate p.length ())

def timeBound (width : Nat) := 5*width+7

end NPOracle.HistoryPairCounterTM
