import Theoretical.Machines.Core.StackPhaseLink
import Theoretical.Tiling.TilingComparisonCall
import Theoretical.Tiling.TilingParityTMModel

namespace NPOracle.GridTiling.TilingEdgeTM

open Turing ThresholdEncoding

structure Edge where
  matching : Matching
  incoming : Bool
  deriving DecidableEq, Fintype

inductive Part where
  | row | column | boundary
  deriving DecidableEq

instance : Fintype Part := Fintype.ofList [.row, .column, .boundary] (by intro p; cases p <;> simp)

def Part.call (e : Edge) : Part → TilingLegalTM.Call
  | .row => .rowInside
  | .column => .colInside
  | .boundary =>
    if e.matching.1 then
      if e.incoming then .rowFirst else .rowLast
    else if e.incoming then .colFirst else .colLast

inductive Stack where
  | legal (k : TilingLegalTM.Stack)
  | parity (k : TilingParityTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .legal k => TilingLegalTM.Alphabet k
  | .parity k => TilingParityTM.Alphabet k

inductive Label where
  | head (e : Edge)
  | compare (e : Edge) (p : Part) (l : TilingLegalTM.Label)
  | next (e : Edge) (p : Part)
  | parity (e : Edge) (l : TilingParityTM.Label)
  | drain (e : Edge)
  | finish
  deriving DecidableEq, Fintype

abbrev Code := TM2.Stmt Alphabet Label (Option Bool)
abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)
abbrev Tapes := (k : Stack) → List (Alphabet k)

def comparisonPhase (e : Edge) (p : Part) :
    StackPhaseLink.Phase TilingLegalTM.Alphabet TilingLegalTM.Label (Option Bool) Alphabet Label (Option Bool) where
  slot := .legal
  alphabet _ := rfl
  load := id
  save := id
  label := .compare e p
  stop := .next e p

def parityPhase (e : Edge) :
    StackPhaseLink.Phase TilingParityTM.Alphabet TilingParityTM.Label (Option Bool) Alphabet Label (Option Bool) where
  slot
    | .width => .legal (.inl .width)
    | k => .parity k
  alphabet k := by cases k <;> rfl
  load := id
  save := id
  label := .parity e
  stop := .drain e

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def emit : List Bool → Code → Code
  | [], tail => tail
  | b :: bits, tail => .push (.legal (.inl .reversed)) (fun _ => b) (emit bits tail)

def headers : List Bool := TilingComparisonTM.pairHeader ++ TilingComparisonTM.pairHeader

def Edge.negation (e : Edge) : List Bool := if e.incoming then TilingLegalTM.negTag else []

def instructions : Label → Code
  | .head e => emit headers (jump (.compare e .row (.prepare .rowInside)))
  | .compare e p l =>
    StackPhaseLink.code (comparisonPhase e p) (TilingLegalTM.redirectComparison (p.call e) .halt l)
  | .next e .row => jump (.compare e .column (.prepare .colInside))
  | .next e .column => emit (TilingComparisonTM.pairHeader ++ e.negation)
      (jump (.parity e (.start e.matching)))
  | .next _ .boundary => jump .finish
  | .parity e l => StackPhaseLink.code (parityPhase e) (TilingParityTM.instructions l)
  | .drain e =>
    .pop (.parity .output) (fun _ x => x) (.branch Option.isSome
      (.push (.legal (.inl .reversed)) (Option.getD · false) (jump (.drain e)))
      (emit e.negation (jump (.compare e .boundary (.prepare (Part.boundary.call e))))))
  | .finish =>
    .pop (.legal (.inl .reversed)) (fun _ x => x) (.branch Option.isSome
      (.push (.legal (.inl .output)) (Option.getD · false) (jump .finish)) (.load (fun _ => none) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .legal (.inl (.word .side))
  k₁ := .legal (.inl .output)
  Γ := Alphabet
  Λ := Label
  main := .head ⟨(false, false), false⟩
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def tapes (s : TilingLegalTM.Tapes) (out : List Bool) : Tapes
  | .legal k => (TilingLegalTM.ready .start s).stk k
  | .parity .output => out
  | .parity _ => []

def config (l : Option Label) (s : TilingLegalTM.Tapes) (out : List Bool := []) : Cfg :=
  ⟨l, none, tapes s out⟩

def ready (l : Label) (s : TilingLegalTM.Tapes) (out : List Bool := []) : Cfg := config (some l) s out

def start (e : Edge) (w : Nat) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ready (.head e) (TilingLegalTM.baseTapes w words false)

def comparison (e : Edge) (p : Part) (w : Nat) (words : TilingLegalTM.Bound → List Bool) : List Bool :=
  TilingLegalTM.callBits (p.call e) w (words (p.call e).bound)

def result (e : Edge) (w : Nat) (words : TilingLegalTM.Bound → List Bool) : List Bool :=
  headers ++ comparison e .row w words ++ comparison e .column w words ++
    TilingComparisonTM.pairHeader ++ e.negation ++ TilingFormulaEncoding.parity w e.matching ++
    e.negation ++ comparison e .boundary w words

def final (e : Edge) (w : Nat) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  config none { TilingLegalTM.baseTapes w words false with output := result e w words }

def timeBound (w : Nat) : Nat := 1000 * (w + 1) ^ 3

end NPOracle.GridTiling.TilingEdgeTM
