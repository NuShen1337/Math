import Theoretical.Tiling.TilingAllFeaturesTMModel
import Theoretical.Tiling.TilingAllChecksTMModel
import Theoretical.Tiling.TilingRecordFrameTMModel

namespace NPOracle.GridTiling.TilingTilePayloadTM

open Turing

inductive Stack where
  | legal (k : TilingLegalTM.Stack)
  | features (k : TilingAllFeaturesTM.Stack)
  | checks (k : TilingAllChecksTM.Stack)
  | reversed | output
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .legal k => TilingLegalTM.Alphabet k
  | .features k => TilingAllFeaturesTM.Alphabet k
  | .checks k => TilingAllChecksTM.Alphabet k
  | .reversed | .output => Option Bool

abbrev Block := TilingRecordFrameTM.Block

inductive Label where
  | legal (l : TilingLegalTM.Label)
  | features (l : TilingAllFeaturesTM.Label)
  | checks (l : TilingAllChecksTM.Label)
  | drain (b : Block)
  | finish
  deriving DecidableEq, Fintype

abbrev Register := Option Bool ⊕ (TilingAllFeaturesTM.Register ⊕ (TilingAllChecksTM.Register ⊕ Option (Option Bool)))
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def legalPhase : StackPhaseLink.Phase TilingLegalTM.Alphabet TilingLegalTM.Label (Option Bool)
    Alphabet Label Register where
  slot := .legal
  alphabet _ := rfl
  load := Sum.elim id fun _ => none
  save := .inl
  label := .legal
  stop := .drain .legal

def featureRegister : TilingAllFeaturesTM.Register := .inl TilingAllFeaturesTM.markerRegister
def checkRegister : TilingAllChecksTM.Register := .inl (.inr (some false))
def neutral : Register := .inr (.inr (.inr none))

def featuresPhase : StackPhaseLink.Phase TilingAllFeaturesTM.Alphabet TilingAllFeaturesTM.Label
    TilingAllFeaturesTM.Register Alphabet Label Register where
  slot := .features
  alphabet _ := rfl
  load := Sum.elim (fun _ => featureRegister) (Sum.elim id (fun _ => featureRegister))
  save := fun r => .inr (.inl r)
  label := .features
  stop := .drain .features

def checksPhase : StackPhaseLink.Phase TilingAllChecksTM.Alphabet TilingAllChecksTM.Label
    TilingAllChecksTM.Register Alphabet Label Register where
  slot := .checks
  alphabet _ := rfl
  load := Sum.elim (fun _ => checkRegister) (Sum.elim (fun _ => checkRegister) (Sum.elim id (fun _ => checkRegister)))
  save := fun r => .inr (.inr (.inl r))
  label := .checks
  stop := .drain .checks

def jump (reg : Register) (l : Label) : Code := .load (fun _ => reg) (.goto fun _ => l)

def afterBlock : Block → Code
  | .legal => jump (.inr (.inl featureRegister)) (.features TilingAllFeaturesTM.main)
  | .features => jump (.inr (.inr (.inl checkRegister))) (.checks (.identity (.flags (.emit .after))))
  | .checks => jump neutral .finish

def savedToken : Register → Option (Option Bool) :=
  Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) id))

def drain (b : Block) (k : Stack) (h : Alphabet k = Bool) : Code :=
  .pop k (fun _ x => .inr (.inr (.inr (x.map fun bit => some (cast h bit)))))
    (.branch (fun r => (savedToken r).isSome)
      (.push .reversed (fun r => (savedToken r).getD none) (jump neutral (.drain b)))
      (.push .reversed (fun _ => none) (afterBlock b)))

def instructions : Label → Code
  | .legal l => StackPhaseLink.code legalPhase (TilingLegalTM.instructions l)
  | .features l => StackPhaseLink.code featuresPhase (TilingAllFeaturesTM.instructions l)
  | .checks l => StackPhaseLink.code checksPhase (TilingAllChecksTM.instructions l)
  | .drain .legal => drain .legal (.legal (.inl .output)) rfl
  | .drain .features => drain .features (.features .output) rfl
  | .drain .checks => drain .checks (.checks .output) rfl
  | .finish =>
    .pop .reversed (fun _ b => .inr (.inr (.inr b))) (.branch (fun r => (savedToken r).isSome)
      (.push .output (fun r => (savedToken r).getD none) (jump neutral .finish)) (.load (fun _ => neutral) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .legal (.inl (.word .side))
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .legal .start
  σ := Register
  initialState := .inl none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Frame where
  legal : TilingLegalTM.Cfg
  features : TilingAllFeaturesTM.Cfg
  checks : TilingAllChecksTM.Cfg
  reversed : List (Option Bool) := []
  output : List (Option Bool) := []

def tapes (s : Frame) : Tapes
  | .legal k => s.legal.stk k
  | .features k => s.features.stk k
  | .checks k => s.checks.stk k
  | .reversed => s.reversed
  | .output => s.output

def start {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ⟨some (.legal .start), .inl none, tapes
    ⟨TilingLegalTM.start w words (tile == T.cornerTile), TilingAllFeaturesTM.start w d words,
      TilingAllChecksTM.start T tile words, [], []⟩⟩

def row {w d : Nat} (T : Instance w d) (tile : Fin d) : TilingRecordFrameTM.Row :=
  ⟨TilingFormulaEncoding.legal T tile, TilingAllFeaturesTM.featurePayload T, TilingAllChecksTM.checkPayload T tile⟩

def timeBound {w d : Nat} (T : Instance w d) (tile : Fin d) : Nat :=
  TilingLegalTM.timeBound w + TilingAllFeaturesTM.timeBound T +
    TilingAllChecksTM.timeBound w d (TilingAllChecksTM.checkPayload T tile).length + 2*(row T tile).marked.length+1

end NPOracle.GridTiling.TilingTilePayloadTM
