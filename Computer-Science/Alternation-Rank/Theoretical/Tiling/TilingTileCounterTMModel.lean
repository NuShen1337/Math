import Theoretical.Tiling.TilingTileCounterRecipeModel
import Theoretical.Machines.Core.StackCopyTM
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.GridTiling.TilingTileCounterTM

open Turing TilingTileSeedRecipe

noncomputable section

abbrev Task := CounterTerm × CountSource

def sources : List CountSource := Finset.univ.toList

def operations : List Task := sources.flatMap fun s => (counterTerms s).map (fun term => (term,s))

inductive Stack where
  | basis (term : CounterTerm) | result (source : CountSource) | scratch
  deriving DecidableEq, Fintype

abbrev Alphabet (_ : Stack) := Unit
abbrev Position := Fin (operations.length+1)
abbrev Label := Position × StackCopyTM.Label
abbrev Cfg := TM2.Cfg Alphabet Label (Option Unit)
abbrev Code := TM2.Stmt Alphabet Label (Option Unit)
abbrev Tapes := Stack → List Unit

def advance (j : Position) (h : j.val < operations.length) : Label := (⟨j.val+1,by omega⟩,.save)

def slot (t : Task) : StackCopyTM.Stack → Stack
  | .source => .basis t.1
  | .scratch => .scratch
  | .target => .result t.2

def phase (j : Position) (h : j.val < operations.length) :
    StackPhaseLink.Phase (StackCopyTM.Alphabet Unit) StackCopyTM.Label (Option Unit) Alphabet Label (Option Unit) where
  slot := slot operations[j.val]
  alphabet _ := rfl
  load := id
  save := id
  label := fun l => (j,l)
  stop := advance j h

def instructions (l : Label) : Code :=
  if h : l.1.val < operations.length then StackPhaseLink.code (phase l.1 h) (StackCopyTM.instructions l.2) else .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .basis .width
  k₁ := .result .identity
  Γ := Alphabet
  Λ := Label
  main := (0,.save)
  σ := Option Unit
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Unit)
  m := instructions

def ready (l : Label) (s : Tapes) : Cfg := ⟨some l, none, s⟩

def initialTapes (basis : CounterTerm → List Unit) : Tapes
  | .basis k => basis k
  | _ => []

def start (basis : CounterTerm → List Unit) : Cfg := ready (0,.save) (initialTapes basis)

def finalTapes (basis : CounterTerm → List Unit) : Tapes
  | .basis k => basis k
  | .result s => (counterTerms s).flatMap basis
  | .scratch => []

def final (basis : CounterTerm → List Unit) : Cfg := ⟨none, none, finalTapes basis⟩

def timeBound (bound : Nat) : Nat := operations.length*(2*(bound+1))+1

end

end NPOracle.GridTiling.TilingTileCounterTM
