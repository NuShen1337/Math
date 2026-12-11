import Theoretical.Machines.Core.ClockedLayerThresholdModel
import Theoretical.Machines.Core.ClockedTM2MachineModel

namespace NPOracle.OracleDiagonal.ClockedLayerMarkTM

open Turing

inductive Slot where
  | remaining | reverseAddress | query
  deriving DecidableEq

inductive Phase where
  | guess | restore | ask
  deriving DecidableEq

instance : Fintype Slot := Fintype.ofList [.remaining, .reverseAddress, .query] (by intro k; cases k <;> simp)
instance : Fintype Phase := Fintype.ofList [.guess, .restore, .ask] (by intro l; cases l <;> simp)

abbrev Alphabet := fun _ : Slot => Bool
abbrev Code := TM2.Stmt Alphabet Phase (Option Bool)
abbrev Cfg := TM2.Cfg Alphabet Phase (Option Bool)

def jump (next : Phase) : Code := .load (fun _ => none) (.goto fun _ => next)

def instructions (choice : Bool) : Phase → Code
  | .guess => .pop .remaining (fun _ top => top) (.branch Option.isSome
      (.push .reverseAddress (fun _ => choice) (jump .guess)) (jump .restore))
  | .restore => .pop .reverseAddress (fun _ top => top) (.branch Option.isSome
      (.push .query (Option.getD · false) (jump .restore)) (jump .ask))
  | .ask => .halt

def machine : FinTM2 where
  K := Slot
  k₀ := .remaining
  k₁ := .query
  Γ := Alphabet
  Λ := Phase
  main := .guess
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions false

/-- A direct base-oracle test occurs at a separately designated label. The
test makes one transition to a terminal configuration. -/
def step (O : Oracle) (choice : Bool) (c : Cfg) : Option Cfg :=
  if c.l = some .ask then some ⟨none, some (O (c.stk .query)), c.stk⟩
  else TM2.step (instructions choice) c

def config (label : Option Phase) (answer : Option Bool) (remaining reverseAddress query : Word) : Cfg :=
  ⟨label, answer, fun | .remaining => remaining | .reverseAddress => reverseAddress | .query => query⟩

def start (addressPrefix : Word) (remaining : Nat) : Cfg :=
  config (some .guess) none (List.replicate remaining true) addressPrefix.reverse []

def terminal (O : Oracle) (address : Word) : Cfg :=
  config none (some (O address)) [] [] address

def clock (addressPrefix : Word) (remaining : Nat) : Nat := addressPrefix.length + 2 * remaining + 3

end NPOracle.OracleDiagonal.ClockedLayerMarkTM
