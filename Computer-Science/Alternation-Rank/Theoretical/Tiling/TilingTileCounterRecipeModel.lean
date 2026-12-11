import Theoretical.Tiling.TilingTileSeedRecipeModel

namespace NPOracle.GridTiling.TilingTileSeedRecipe

inductive CounterTerm where
  | one | width | tiles | square
  | half (half : TilingEqualityFlagsTM.Half)
  deriving DecidableEq, Fintype

/-- Each wire-index counter uses a fixed number of unary additions of the
width, tile count, or explicit table length. -/
def counterTerms : CountSource → List CounterTerm
  | .width => [.width]
  | .half h => [.half h]
  | .marker .real => [.width, .width, .one]
  | .marker (.presence m) =>
    List.replicate (2+2*(matchingSlots m).val) .width ++ List.replicate (2+(matchingSlots m).val) .one
  | .row m col => List.replicate (2+2*(matchingSlots m).val+(if col then 1 else 0)) .width ++
    List.replicate (3+(matchingSlots m).val) .one
  | .identity => List.replicate 10 .width ++ List.replicate 6 .one
  | .check m => List.replicate 10 .width ++ List.replicate 6 .one ++ [.tiles] ++
    List.replicate (matchingSlots m).val .square

def CounterTerm.count {d : Nat} (w : Nat) (tile : Fin d) : CounterTerm → Nat
  | .one => 1
  | .width => w
  | .tiles => d
  | .square => d*d
  | .half .before => tile.val
  | .half .after => d-tile.val-1

end NPOracle.GridTiling.TilingTileSeedRecipe
