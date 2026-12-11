import Theoretical.Rank.NondeterministicTimeModel
import Theoretical.Tiling.TilingInputModel

namespace NPOracle.NondeterministicTime

def PolyReduces (source target : List Bool → Prop) : Prop :=
  ∃ reduce : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id reduce) ∧
    ∀ word, source word ↔ target (reduce word)

def NEXP₂Hard (language : List Bool → Prop) : Prop :=
  ∀ source, NEXP₂ source → PolyReduces source language

def NEXP₂Complete (language : List Bool → Prop) : Prop := NEXP₂ language ∧ NEXP₂Hard language

/-- The rule table and the corner symbol are fixed. Input words supply
only a side length with those same rules. -/
def FixedTilingLanguage (header : GridTiling.TilingInput) (word : List Bool) : Prop :=
  ∃ side : Nat, GridTiling.readTilingInput word = some {header with side := side} ∧
    GridTiling.FullTiling {header with side := side : GridTiling.TilingInput}.grid

end NPOracle.NondeterministicTime
