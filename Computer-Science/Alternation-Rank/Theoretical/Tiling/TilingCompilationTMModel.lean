import Theoretical.Tiling.TilingSeedCompilerTMModel
import Theoretical.Tiling.TilingTileRowsTMModel
import Theoretical.Tiling.TilingTileRowsBoundsModel
import Theoretical.Tiling.TilingRoleTMModel
import Theoretical.Tiling.TilingRoleCountTMModel
import Theoretical.Tiling.TilingSignTMModel
import Theoretical.Tiling.TilingOutputTMModel

namespace NPOracle.GridTiling.TilingCompilationTM

open Turing TilingTileSeedRecipe

noncomputable section

inductive Stack where
  | seed (k : TilingSeedCompilerTM.Stack)
  | rows (k : TilingTileRowsTM.Stack)
  | role (k : TilingRoleTM.Stack)
  | arity (k : TilingRoleCountTM.Stack)
  | frame (k : TilingRecordFrameTM.Stack)
  | sign (k : TilingSignTM.Stack)
  | output (k : TilingOutputTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .seed k => TilingSeedCompilerTM.Alphabet k
  | .rows k => TilingTileRowsTM.Alphabet k
  | .role k => TilingRoleTM.Alphabet k
  | .arity k => TilingRoleCountTM.Alphabet k
  | .frame k => TilingRecordFrameTM.Alphabet k
  | .sign k => TilingSignTM.Alphabet k
  | .output k => TilingOutputTM.Alphabet k

inductive Label where
  | seed (l : TilingSeedCompilerTM.Label) | seeded
  | rows (l : TilingTileRowsTM.Label) | enterRoles
  | role (l : TilingRoleTM.Label) | enterArity
  | arity (l : TilingRoleCountTM.Label) | enterFrames
  | frame (l : TilingRecordFrameTM.Label) | enterSigns
  | sign (l : TilingSignTM.Label) | enterOutput
  | output (l : TilingOutputTM.Label) | done
  deriving DecidableEq, Fintype

inductive Register where
  | seed (r : TilingSeedCompilerTM.Register)
  | rows (r : TilingTileRowsTM.Register)
  | role (r : TilingRoleTM.Register)
  | arity (r : Option TilingSignWord.Role)
  | frame (r : TilingRecordFrameTM.Register)
  | sign (r : TilingSignTM.Register)
  | output (r : TilingOutputTM.Register)
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def remainingSlot : Stack := .seed (TilingSeedCompilerTM.prepSlot (.basis (.half .after)))
def cornerSlot : Stack := .seed (.raw (.parse .corner))
def widthSlot : Stack := .seed (TilingSeedCompilerTM.prepSlot (.basis .width))
def tileSlot : Stack := .seed (TilingSeedCompilerTM.prepSlot (.basis .tiles))

def rowsSlot : TilingTileRowsTM.Stack → Stack
  | .seed k => .seed (.seed k)
  | .remaining => remainingSlot
  | .untilCorner => cornerSlot
  | k => .rows k

def roleSlot : TilingRoleTM.Stack → Stack
  | .count false => widthSlot
  | .count true => tileSlot
  | k => .role k

def aritySlot : TilingRoleCountTM.Stack → Stack
  | .source => .role .output
  | k => .arity k

def frameSlot : TilingRecordFrameTM.Stack → Stack
  | .pending => .rows .output
  | .counter .tiles => tileSlot
  | .counter k => .arity (.count k)
  | k => .frame k

def signSlot : TilingSignTM.Stack → Stack
  | .pending => .role .output
  | k => .sign k

def outputSlot : TilingOutputTM.Stack → Stack
  | .queries => .role .queries
  | .field .signs => .sign .output
  | .field .formula => .frame .output
  | .field .threshold => .seed (.raw (.arithmetic .threshold))
  | k => .output k

def seedPhase : StackPhaseLink.Phase TilingSeedCompilerTM.Alphabet TilingSeedCompilerTM.Label TilingSeedCompilerTM.Register
    Alphabet Label Register where
  slot := .seed
  alphabet _ := rfl
  load := fun | .seed r => r | _ => TilingSeedCompilerTM.machine.initialState
  save := .seed
  label := .seed
  stop := .seeded

def rowsPhase : StackPhaseLink.Phase TilingTileRowsTM.Alphabet TilingTileRowsTM.Label TilingTileRowsTM.Register
    Alphabet Label Register where
  slot := rowsSlot
  alphabet k := by cases k <;> rfl
  load := fun | .rows r => r | _ => .inl none
  save := .rows
  label := .rows
  stop := .enterRoles

def rolePhase : StackPhaseLink.Phase TilingRoleTM.Alphabet TilingRoleTM.Label TilingRoleTM.Register Alphabet Label Register where
  slot := roleSlot
  alphabet k := by cases k with | count b => cases b <;> rfl | _ => rfl
  load := fun | .role r => r | _ => TilingRoleTM.clear
  save := .role
  label := .role
  stop := .enterArity

def arityPhase : StackPhaseLink.Phase TilingRoleCountTM.Alphabet TilingRoleCountTM.Label (Option TilingSignWord.Role)
    Alphabet Label Register where
  slot := aritySlot
  alphabet k := by cases k <;> rfl
  load := fun | .arity r => r | _ => none
  save := .arity
  label := .arity
  stop := .enterFrames

def framePhase : StackPhaseLink.Phase TilingRecordFrameTM.Alphabet TilingRecordFrameTM.Label TilingRecordFrameTM.Register
    Alphabet Label Register where
  slot := frameSlot
  alphabet k := by cases k with | counter k => cases k <;> rfl | _ => rfl
  load := fun | .frame r => r | _ => none
  save := .frame
  label := .frame
  stop := .enterSigns

def signPhase : StackPhaseLink.Phase TilingSignTM.Alphabet TilingSignTM.Label TilingSignTM.Register Alphabet Label Register where
  slot := signSlot
  alphabet k := by cases k <;> rfl
  load := fun | .sign r => r | _ => TilingSignTM.clear
  save := .sign
  label := .sign
  stop := .enterOutput

def outputPhase : StackPhaseLink.Phase TilingOutputTM.Alphabet TilingOutputTM.Label TilingOutputTM.Register
    Alphabet Label Register where
  slot := outputSlot
  alphabet k := by cases k with | field f => cases f <;> rfl | _ => rfl
  load := fun | .output r => r | _ => TilingOutputTM.clear
  save := .output
  label := .output
  stop := .done

def seedFinished : TilingSeedCompilerTM.Register → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

def jump (r : Register) (l : Label) : Code := .load (fun _ => r) (.goto fun _ => l)

def instructions : Label → Code
  | .seed l => StackPhaseLink.code seedPhase (TilingSeedCompilerTM.instructions l)
  | .seeded => .branch (fun r => seedFinished (seedPhase.load r))
      (jump (.rows (.inl none)) (.rows (.snapshot (0,false)))) .halt
  | .rows l => StackPhaseLink.code rowsPhase (TilingTileRowsTM.instructions l)
  | .enterRoles => jump (.role TilingRoleTM.clear) (.role (.scan (.clock false)))
  | .role l => StackPhaseLink.code rolePhase (TilingRoleTM.instructions l)
  | .enterArity => jump (.arity none) (.arity .scan)
  | .arity l => StackPhaseLink.code arityPhase (TilingRoleCountTM.instructions l)
  | .enterFrames => jump (.frame none) (.frame .start)
  | .frame l => StackPhaseLink.code framePhase (TilingRecordFrameTM.instructions l)
  | .enterSigns => jump (.sign TilingSignTM.clear) (.sign (.row false))
  | .sign l => StackPhaseLink.code signPhase (TilingSignTM.instructions l)
  | .enterOutput => jump (.output TilingOutputTM.clear) (.output .queries)
  | .output l => StackPhaseLink.code outputPhase (TilingOutputTM.instructions l)
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .seed (.raw TilingRuleInputTM.source)
  k₁ := .output .output
  Γ := Alphabet
  Λ := Label
  main := .seed (.raw (.parse .tiles))
  σ := Register
  initialState := .seed TilingSeedCompilerTM.machine.initialState
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def tileCoefficient : Nat := 10^11 * (TilingKeyRowTM.bankSlots.length+1) *
  (StackRunSize.machineBound TilingKeyTestTM.machine+1)

def seedCoefficient : Nat := 100 + 4*TilingTileCounterTM.operations.length + 52*TilingTileSeedLoaderTM.bankSlots.length

def timeBoundAt (rate length : Nat) : Nat := (seedCoefficient+TilingTileRowsTM.rowsClockCoefficient rate+100000)*(length+1)^8

def timeBound (length : Nat) : Nat := timeBoundAt tileCoefficient length

def TileClockCertificate (rate : Nat) : Prop :=
  ∀ {w d n : Nat} (T : Instance w d) (tile : Fin d), w ≤ n → d ≤ n →
    (encodeGlobalTiling T).length ≤ 2500*(n+1)^7 → TilingTilePayloadTM.timeBound T tile ≤ rate*(n+1)^7

end

end NPOracle.GridTiling.TilingCompilationTM
