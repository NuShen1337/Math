import Theoretical.Tiling.TilingCompilationTM
import Theoretical.Tiling.TilingTilePayloadBounds

namespace NPOracle.GridTiling.TilingCompilationTM

open Turing StateTransition

/-- The single-row clock supplies a uniform coefficient for the finite
compiler, independent of the raw input and the index of the tile. -/
theorem tileClockExists : ∃ rate, TileClockCertificate rate :=
  ⟨_, @TilingTilePayloadTM.timeBound_polynomial⟩

/-- One finite machine computes the entire reduction on all raw bit strings
with a uniform degree-eight time bound. -/
theorem run_compilation : ∃ rate : Nat, ∀ raw : List Bool,
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c)
      (timeBoundAt rate raw.length)) ∧
      machine.step c = none ∧ c.stk (.output .output) = reduceTilingGlobal raw := by
  obtain ⟨rate, certified⟩ := tileClockExists
  exact ⟨rate, run_compilation_at rate certified⟩

/-- The same uniformly timed machine realizes a many-one reduction from
the raw tiling language to the original threshold wire language. -/
theorem run_reduction : ∃ rate : Nat, ∀ raw : List Bool,
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c)
      (timeBoundAt rate raw.length)) ∧ machine.step c = none ∧
      (GlobalRankEncoding.Language (c.stk (.output .output)) ↔ TilingLanguage raw) := by
  obtain ⟨rate, certified⟩ := tileClockExists
  exact ⟨rate, run_reduction_at rate certified⟩

end NPOracle.GridTiling.TilingCompilationTM
