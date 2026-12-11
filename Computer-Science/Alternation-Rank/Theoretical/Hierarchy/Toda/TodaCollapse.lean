import Theoretical.Hierarchy.Toda.TodaThreeBlocks
import Theoretical.Hierarchy.Toda.TodaUniform
import Theoretical.Hierarchy.Toda.TodaNPOracle

namespace NPOracle.TodaExistential.Timed

open BitOracleTime BitOracleReplay BitOracleFinite BitOracleCount BitQuerySubstitution

variable {L : List Bool → Prop}

theorem sat_bpp_in_ph (h : BPPWithSAT L) : InPH L :=
  three_in_ph (adaptive_containment L h).1

theorem bpp_np_in_ph {O : List Bool → Prop} (ho : InNP O) (h : RandomizedWith O L) : InPH L :=
  sat_bpp_in_ph (replace_randomized ho h)

theorem collapse_sat (h : EventuallyCount ∨ EventuallyBPPWithSAT parityLanguage) :
    (InPH L ↔ BPPWithSAT L) ∧
    (InPH L ↔ ThreeBlockTime.Defines true (characteristic L)) ∧
    (InPH L ↔ ThreeBlockTime.Defines false (characteristic L)) :=
  ⟨⟨fun hl => (ph_simulation hl h).1,sat_bpp_in_ph⟩,
    ⟨fun hl => (ph_simulation hl h).2.1,three_in_ph⟩,
    ⟨fun hl => (ph_simulation hl h).2.2,three_in_ph⟩⟩

end NPOracle.TodaExistential.Timed
