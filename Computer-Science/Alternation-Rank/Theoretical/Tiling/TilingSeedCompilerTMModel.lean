import Theoretical.Tiling.TilingFieldPreparationTMModel
import Theoretical.Tiling.TilingTileCounterTMModel
import Theoretical.Tiling.TilingTileSeedLoaderTMModel

namespace NPOracle.GridTiling.TilingSeedCompilerTM

open Turing TilingTileSeedRecipe

noncomputable section

inductive Stack where
  | raw (k : TilingRuleInputTM.Stack)
  | prepared (k : TilingFieldPreparationTM.Stack)
  | count (k : CountSource) | countScratch
  | seed (k : TilingTilePayloadTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .raw k => TilingRuleInputTM.Alphabet k
  | .prepared k => TilingFieldPreparationTM.Alphabet k
  | .count _ | .countScratch => Unit
  | .seed k => TilingTilePayloadTM.Alphabet k

inductive Label where
  | raw (l : TilingRuleInputTM.Label) | check
  | prepare (l : TilingFieldPreparationTM.Label) | enterCounters
  | count (l : TilingTileCounterTM.Label) | enterLoader
  | load (l : TilingTileSeedLoaderTM.Label) | done
  deriving DecidableEq, Fintype

abbrev Register := TilingRuleInputTM.Register ⊕
  (TilingFieldPreparationTM.Register ⊕ (Option Unit ⊕ TilingTileSeedLoaderTM.Register))
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def prepSlot : TilingFieldPreparationTM.Stack → Stack
  | .sideLittle => .raw (.arithmetic .side)
  | .widthBits => .raw (.arithmetic .width)
  | .cornerCount => .raw (.parse .corner)
  | .basis .tiles => .raw TilingRuleInputTM.width
  | .word (.bound .previous) => .raw (.arithmetic .predecessor)
  | .word (.rule false) => .raw TilingRuleInputTM.horizontal
  | .word (.rule true) => .raw TilingRuleInputTM.vertical
  | k => .prepared k

def counterSlot : TilingTileCounterTM.Stack → Stack
  | .basis term => prepSlot (.basis term)
  | .result source => .count source
  | .scratch => .countScratch

def loaderSlot : TilingTileSeedLoaderTM.Stack → Stack
  | .word source => prepSlot (.word source)
  | .count source => .count source
  | .corner => prepSlot .cornerFlag
  | .savedWord => prepSlot .savedWord
  | .savedCount => prepSlot .savedCount
  | .seed k => .seed k

def rawStart : TilingRuleInputTM.Register := .inl TilingInputTM.clear

def rawPhase : StackPhaseLink.Phase TilingRuleInputTM.Alphabet TilingRuleInputTM.Label TilingRuleInputTM.Register
    Alphabet Label Register where
  slot := .raw
  alphabet _ := rfl
  load := Sum.elim id fun _ => rawStart
  save := .inl
  label := .raw
  stop := .check

def prepPhase : StackPhaseLink.Phase TilingFieldPreparationTM.Alphabet TilingFieldPreparationTM.Label
    TilingFieldPreparationTM.Register Alphabet Label Register where
  slot := prepSlot
  alphabet k := by
    cases k with
    | word k => cases k with | bound b => cases b <;> rfl | rule v => cases v <;> rfl
    | basis term => cases term <;> rfl
    | _ => rfl
  load := Sum.elim (fun _ => .inl none) (Sum.elim id fun _ => .inl none)
  save := fun r => .inr (.inl r)
  label := .prepare
  stop := .enterCounters

def counterPhase : StackPhaseLink.Phase TilingTileCounterTM.Alphabet TilingTileCounterTM.Label (Option Unit)
    Alphabet Label Register where
  slot := counterSlot
  alphabet k := by cases k with | basis term => cases term <;> rfl | _ => rfl
  load := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim id fun _ => none))
  save := fun r => .inr (.inr (.inl r))
  label := .count
  stop := .enterLoader

def loaderPhase : StackPhaseLink.Phase TilingTileSeedLoaderTM.Alphabet TilingTileSeedLoaderTM.Label TilingTileSeedLoaderTM.Register
    Alphabet Label Register where
  slot := loaderSlot
  alphabet k := by
    cases k with
    | word s => cases s with | bound b => cases b <;> rfl | rule v => cases v <;> rfl
    | _ => rfl
  load := Sum.elim (fun _ => {}) (Sum.elim (fun _ => {}) (Sum.elim (fun _ => {}) id))
  save := fun r => .inr (.inr (.inr r))
  label := .load
  stop := .done

def arithmeticFinished : TilingRuleInputTM.Register → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

def jump (r : Register) (l : Label) : Code := .load (fun _ => r) (.goto fun _ => l)

def instructions : Label → Code
  | .raw l => StackPhaseLink.code rawPhase (TilingRuleInputTM.instructions l)
  | .check => .branch (fun r => arithmeticFinished (rawPhase.load r)) (jump (prepPhase.save (.inl none)) (.prepare .start)) .halt
  | .prepare l => StackPhaseLink.code prepPhase (TilingFieldPreparationTM.instructions l)
  | .enterCounters => jump (counterPhase.save none) (.count (0,.save))
  | .count l => StackPhaseLink.code counterPhase (TilingTileCounterTM.instructions l)
  | .enterLoader => jump (loaderPhase.save {}) (.load (0,.save))
  | .load l => StackPhaseLink.code loaderPhase (TilingTileSeedLoaderTM.instructions l)
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .raw TilingRuleInputTM.source
  k₁ := .seed (.legal (.inl (.word .side)))
  Γ := Alphabet
  Λ := Label
  main := .raw (.parse .tiles)
  σ := Register
  initialState := rawPhase.save rawStart
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def decoded (f : TilingInputTM.Fields) (validCorner : f.corner < f.tiles) : TilingInput where
  tiles := f.tiles
  side := ThresholdEncoding.readNat f.side
  corner := ⟨f.corner, validCorner⟩
  horizontal := ThresholdEncoding.readTable f.rules
  vertical := ThresholdEncoding.readTable (f.rules.drop (f.tiles*f.tiles))

def canonicalWords (f : TilingInputTM.Fields) (b : TilingLegalTM.Bound) : List Bool :=
  (TilingFieldPreparationTM.finalFrame f).words (.bound b)

def basisWords (f : TilingInputTM.Fields) : CounterTerm → List Unit := (TilingFieldPreparationTM.finalFrame f).basis

def preparedFields (f : TilingInputTM.Fields) : Fields where
  word := (TilingFieldPreparationTM.finalFrame f).words
  count := fun source => (TilingTileCounterTM.finalTapes (basisWords f)) (.result source)
  corner := f.corner == 0

def blank : Tapes := fun _ => []

def rawBank (f : TilingInputTM.Fields) : Tapes := StackPhaseLink.place rawPhase blank (TilingRuleInputTM.resultBank f)

def preppedBank (f : TilingInputTM.Fields) : Tapes :=
  StackPhaseLink.place prepPhase (rawBank f) (TilingFieldPreparationTM.final f).stk

def countedBank (f : TilingInputTM.Fields) : Tapes :=
  StackPhaseLink.place counterPhase (preppedBank f) (TilingTileCounterTM.final (basisWords f)).stk

def seedBank (f : TilingInputTM.Fields) : Tapes :=
  StackPhaseLink.place loaderPhase (countedBank f) (TilingTileSeedLoaderTM.final (preparedFields f)).stk

def final (f : TilingInputTM.Fields) : Cfg := ⟨none, loaderPhase.save {}, seedBank f⟩

def timeBound (length : Nat) : Nat :=
  (100+4*TilingTileCounterTM.operations.length+52*TilingTileSeedLoaderTM.bankSlots.length)*(length+1)^2

end

end NPOracle.GridTiling.TilingSeedCompilerTM
