import Theoretical.Hierarchy.Toda.TodaH1Model
import Theoretical.Hierarchy.Toda.TodaSATPorts

namespace NPOracle.TodaExistential.Timed

open BitOracleTime BitOracleReplay BitOracleFinite BitOracleCount BitQuerySubstitution

variable {L : List Bool → Prop}

theorem bpp_np_iff_sat : InBPPNP L ↔ BPPWithSAT L := by
  constructor
  · rintro ⟨O,ho,h⟩
    exact replace_randomized ho h
  · intro h
    exact ⟨CircuitSATGeneratorTM.SAT,sat_in_np,h⟩

theorem randomized_upper (hl : InBPPNP L) : InSigmaThree L ∧ InPiThree L :=
  adaptive_containment _ (bpp_np_iff_sat.mp hl)

/-- The parity route of H1. Exact binary counting also suffices via the
low bit. The cutoff in either hypothesis is removed by a finite table. -/
theorem h1_parity (h : EventuallyCount ∨ EventuallyBPPWithSAT parityLanguage) :
    InPH = InBPPNP ∧ InBPPNP = InSigmaThree ∧ InSigmaThree = InPiThree := by
  have first : InPH = InBPPNP := funext fun _ =>
    propext ((collapse_sat h).1.trans bpp_np_iff_sat.symm)
  have second : InPH = InSigmaThree := funext fun _ => propext (collapse_sat h).2.1
  have third : InPH = InPiThree := funext fun _ => propext (collapse_sat h).2.2
  exact ⟨first,first.symm.trans second,second.symm.trans third⟩

theorem h1_all_lengths (h : InBPPNP parityLanguage) :
    InPH = InBPPNP ∧ InBPPNP = InSigmaThree ∧ InSigmaThree = InPiThree := by
  obtain ⟨M,coins,time,run⟩ := bpp_np_iff_sat.mp h
  exact h1_parity (.inr ⟨0,M,coins,time,fun w _ => run w⟩)

theorem eventual_np_iff_sat : EventuallyDecideNP L ↔ EventuallyBPPWithSAT L := by
  constructor
  · rintro ⟨O,ho,cut,M,c,p,works⟩
    obtain ⟨A,t,sub⟩ := replace_random_tapes ho M c p
    refine ⟨cut,A,c,t,fun w hw => ?_⟩
    obtain ⟨out,run,err⟩ := works w hw
    exact ⟨out,fun u => sub w u [out u] (run u),err⟩
  · exact fun h => ⟨_,sat_in_np,h⟩

theorem eventual_exact_iff_sat : EventuallyExactNP TodaCountLift.exactCount ↔ EventuallyCount := by
  constructor
  · rintro ⟨O,ho,cut,M,c,p,works⟩
    obtain ⟨A,t,sub⟩ := replace_random_tapes ho M c p
    refine ⟨cut,A,c,t,fun w hw => ?_⟩
    obtain ⟨out,run,err⟩ := works w hw
    exact ⟨out,fun u => sub w u (out u) (run u),err⟩
  · exact fun h => ⟨_,sat_in_np,h⟩

theorem h1_np (h : EventuallyExactNP TodaCountLift.exactCount ∨ EventuallyDecideNP parityLanguage) :
    InPH = InBPPNP ∧ InBPPNP = InSigmaThree ∧ InSigmaThree = InPiThree :=
  h1_parity (h.imp eventual_exact_iff_sat.mp eventual_np_iff_sat.mp)

end NPOracle.TodaExistential.Timed
