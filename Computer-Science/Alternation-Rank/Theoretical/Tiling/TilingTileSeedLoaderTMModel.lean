import Theoretical.Tiling.TilingTileSeedRecipeModel
import Theoretical.Tiling.TilingTileRowsTMModel
import Theoretical.Machines.Core.StackCopyTMModel

namespace NPOracle.GridTiling.TilingTileSeedLoaderTM

open Turing TilingTileSeedRecipe

noncomputable section

abbrev PayloadStack := TilingTilePayloadTM.Stack
abbrev bankSlots := TilingTileRowsTM.bankSlots

inductive Stack where
  | word (source : WordSource) | count (source : CountSource) | corner
  | savedWord | savedCount
  | seed (k : PayloadStack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .word _ | .corner | .savedWord => Bool
  | .count _ | .savedCount => Unit
  | .seed k => TilingTilePayloadTM.Alphabet k

abbrev Position := Fin (bankSlots.length+1)
abbrev Label := Position × StackCopyTM.Label

structure Register where
  bit : Option Bool := none
  unit : Option Unit := none
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def advance (j : Position) (h : j.val < bankSlots.length) : Label := (⟨j.val+1, by omega⟩, .save)

def jump (j : Label) : Code := .load (fun _ => {}) (.goto fun _ => j)

def wordPhase (j : Position) (h : j.val < bankSlots.length) (s : WordSource)
    (cell : Bool = TilingTilePayloadTM.Alphabet bankSlots[j.val]) :
    StackPhaseLink.Phase (StackCopyTM.Alphabet Bool) StackCopyTM.Label (Option Bool) Alphabet Label Register where
  slot
    | .source => .word s
    | .scratch => .savedWord
    | .target => .seed bankSlots[j.val]
  alphabet k := by cases k <;> first | rfl | exact cell
  load := Register.bit
  save := fun b => {bit := b}
  label := fun l => (j,l)
  stop := advance j h

def countPhase (j : Position) (h : j.val < bankSlots.length) (s : CountSource)
    (cell : Unit = TilingTilePayloadTM.Alphabet bankSlots[j.val]) :
    StackPhaseLink.Phase (StackCopyTM.Alphabet Unit) StackCopyTM.Label (Option Unit) Alphabet Label Register where
  slot
    | .source => .count s
    | .scratch => .savedCount
    | .target => .seed bankSlots[j.val]
  alphabet k := by cases k <;> first | rfl | exact cell
  load := Register.unit
  save := fun b => {unit := b}
  label := fun l => (j,l)
  stop := advance j h

def loadTape (j : Position) (h : j.val < bankSlots.length) (l : StackCopyTM.Label) :
    Seed (TilingTilePayloadTM.Alphabet bankSlots[j.val]) → Code
  | .blank => jump (advance j h)
  | .word s cell => StackPhaseLink.code (wordPhase j h s cell) (StackCopyTM.instructions l)
  | .count s cell => StackPhaseLink.code (countPhase j h s cell) (StackCopyTM.instructions l)
  | .corner cell => .peek .corner (fun _ b => {bit := b})
      (.push (.seed bankSlots[j.val]) (fun r => cast cell (r.bit.getD false)) (jump (advance j h)))
  | .bit b cell => .push (.seed bankSlots[j.val]) (fun _ => cast cell b) (jump (advance j h))
  | .positiveAtom cell => .push (.seed bankSlots[j.val]) (fun _ => cast cell (some true)) (jump (advance j h))

def instructions (l : Label) : Code :=
  if h : l.1.val < bankSlots.length then loadTape l.1 h l.2 (recipe bankSlots[l.1.val]) else .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .word (.bound .side)
  k₁ := .seed (.legal (.inl (.word .side)))
  Γ := Alphabet
  Λ := Label
  main := (0,.save)
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def held (f : Fields) (s : Tapes) : Prop :=
  (∀ b, s (.word b) = f.word b) ∧ (∀ n, s (.count n) = f.count n) ∧
    s .corner = [f.corner] ∧ s .savedWord = [] ∧ s .savedCount = []

def initialTapes (f : Fields) : Tapes
  | .word b => f.word b
  | .count n => f.count n
  | .corner => [f.corner]
  | _ => []

def ready (l : Label) (s : Tapes) : Cfg := ⟨some l, {}, s⟩

def start (f : Fields) : Cfg := ready (0,.save) (initialTapes f)

def finalTapes (f : Fields) : Tapes
  | .seed k => (recipe k).contents f
  | k => initialTapes f k

def final (f : Fields) : Cfg := ⟨none, {}, finalTapes f⟩

def timeBound (inputBound : Nat) : Nat := bankSlots.length*(2*(inputBound+1))+1

end

end NPOracle.GridTiling.TilingTileSeedLoaderTM
