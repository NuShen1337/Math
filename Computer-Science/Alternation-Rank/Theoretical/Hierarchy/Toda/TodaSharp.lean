import Theoretical.Hierarchy.Advice.CountReplayTime
import Theoretical.Hierarchy.Toda.TodaSharpStream

namespace NPOracle.TodaExistential.Timed

open BitOracleTime BitOracleReplay CountAccess

variable {L : List Bool → Prop}

theorem sharp_p_simulation (h : EventuallyExactNP TodaCountLift.exactCount)
    (hl : InPSharpP L) : InBPPNP L := by
  obtain ⟨f,hf,M,t,hm⟩ := hl
  obtain ⟨p,fits⟩ := width_exists hf
  obtain ⟨clock,run⟩ := CountReplay.compile M p f fits hm
  have oracle := stream_bpp (sharp_bit_bpp (eventual_exact_iff_sat.mp h) hf) p
  exact bpp_np_iff_sat.mpr (AdaptiveBit.closed oracle _ clock run)

theorem sharp_p_ph (h : EventuallyExactNP TodaCountLift.exactCount)
    (hl : InPSharpP L) : InPH L :=
  sat_bpp_in_ph (bpp_np_iff_sat.mp (sharp_p_simulation h hl))

end NPOracle.TodaExistential.Timed
