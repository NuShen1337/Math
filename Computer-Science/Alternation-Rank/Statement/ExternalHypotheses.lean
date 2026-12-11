import Theoretical.Hierarchy.H2.H2LownessModel
import Theoretical.Hierarchy.FixedMod.FixedModH2Model
import Theoretical.Games.GameComplexityG2Model
import Theoretical.Games.GameComplexityG5Model
import Theoretical.Reverse.ReverseGameComplexityModel

/-! Explicit `Prop` interfaces for external theorems and the open AK02 Theorem 23 claim.
None of these statements are declared as Lean `axiom`s. -/

namespace NPOracle.ExternalHypotheses

export NPOracle.H2Lowness (ArvindKoblerNPMVLowness)
export NPOracle.FixedModH2 (AKLownessHypothesis PrimeAKLownessHypothesis
  ShiftAKLownessHypothesis PHAKLownessHypothesis)
export NPOracle.GameComplexity (FeigeLovaszMIP NExpNotNSubexp WilliamsLowerBound)
export NPOracle.ReverseGame (FeigeLovaszMIP₂)

end NPOracle.ExternalHypotheses
