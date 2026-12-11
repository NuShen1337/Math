import Theoretical.Tiling.TilingTilePayloadTMModel

namespace NPOracle.GridTiling.TilingTileSeedRecipe

inductive WordSource where
  | bound (bound : TilingLegalTM.Bound)
  | rule (vertical : Bool)
  deriving DecidableEq, Fintype

inductive CountSource where
  | width
  | half (half : TilingEqualityFlagsTM.Half)
  | marker (mark : TilingFeatureMarkerTM.Marker)
  | row (matching : Matching) (column : Bool)
  | identity
  | check (matching : Matching)
  deriving DecidableEq, Fintype

inductive Seed (α : Type) where
  | blank
  | word (source : WordSource) (cell : Bool = α)
  | count (source : CountSource) (cell : Unit = α)
  | corner (cell : Bool = α)
  | bit (value : Bool) (cell : Bool = α)
  | positiveAtom (cell : Option Bool = α)

structure Fields where
  word : WordSource → List Bool
  count : CountSource → List Unit
  corner : Bool

def Seed.contents {α : Type} (f : Fields) : Seed α → List α
  | .blank => []
  | .word s h => cast (congrArg List h) (f.word s)
  | .count s h => cast (congrArg List h) (f.count s)
  | .corner h => [cast h f.corner]
  | .bit b h => [cast h b]
  | .positiveAtom h => [cast h (some true)]

def legal : (k : TilingLegalTM.Stack) → Seed (TilingLegalTM.Alphabet k)
  | .inl (.word b) => .word (.bound b) rfl
  | .inl .width => .count .width rfl
  | .inl .corner => .corner rfl
  | _ => .blank

def edgeLegal : (k : TilingLegalTM.Stack) → Seed (TilingLegalTM.Alphabet k)
  | .inl .corner => .bit false rfl
  | k => legal k

def edge : (k : TilingEdgeTM.Stack) → Seed (TilingEdgeTM.Alphabet k)
  | .legal k => edgeLegal k
  | _ => .blank

def marker (mark : TilingFeatureMarkerTM.Marker) : (k : TilingFeatureMarkerTM.Stack) → Seed (TilingFeatureMarkerTM.Alphabet k)
  | .body (.edge _ k) => edge k
  | .agreement (.atom .mask) => .positiveAtom rfl
  | .agreement (.atom .index) => .count (.marker mark) rfl
  | _ => .blank

def keyRow (m : Matching) (col : Bool) : (k : TilingKeyRowTM.Stack) → Seed (TilingKeyRowTM.Alphabet k)
  | .width | .remaining => .count .width rfl
  | .slot => .count (.row m col) rfl
  | .word b => .word (.bound b) rfl
  | _ => .blank

def feature : (k : TilingAllFeaturesTM.Stack) → Seed (TilingAllFeaturesTM.Alphabet k)
  | .realMark k => marker .real k
  | .matching m (.presence k) => marker (.presence m) k
  | .matching m (.row col k) => keyRow m col k
  | _ => .blank

def flags : (k : TilingEqualityFlagsTM.Stack) → Seed (TilingEqualityFlagsTM.Alphabet k)
  | .count h => .count (.half h) rfl
  | _ => .blank

def stream (source : CountSource) : (k : TilingCheckStreamTM.Stack) → Seed (TilingCheckStreamTM.Alphabet k)
  | .index => .count source rfl
  | _ => .blank

def check : (k : TilingAllChecksTM.Stack) → Seed (TilingAllChecksTM.Alphabet k)
  | .identity (.flags k) => flags k
  | .identity (.stream k) => stream .identity k
  | .matching _ (.edge _ k) => edge k
  | .matching _ (.checks (.schedule (.flags k))) => flags k
  | .matching m (.checks (.schedule (.pair .rules))) => .word (.rule m.1) rfl
  | .matching m (.checks (.stream k)) => stream (.check m) k
  | _ => .blank

def recipe : (k : TilingTilePayloadTM.Stack) → Seed (TilingTilePayloadTM.Alphabet k)
  | .legal k => legal k
  | .features k => feature k
  | .checks k => check k
  | _ => .blank

def value {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool) : Fields where
  word
    | .bound b => words b
    | .rule direction => ThresholdEncoding.encodeTable (permitted T direction)
  count
    | .width => List.replicate w ()
    | .half .before => List.replicate tile.val ()
    | .half .after => List.replicate (d-tile.val-1) ()
    | .marker m => List.replicate (TilingFeatureMarkerTM.slotWire w d m) ()
    | .row m col => List.replicate (TilingKeyRowTM.firstKeyWire w m col) ()
    | .identity => List.replicate (TilingIdentityChecksTM.initialWire w) ()
    | .check m => List.replicate (TilingCheckStreamTM.firstWire w d m) ()
  corner := tile == T.cornerTile

end NPOracle.GridTiling.TilingTileSeedRecipe
