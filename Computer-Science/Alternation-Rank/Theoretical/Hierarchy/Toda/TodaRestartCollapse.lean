import Theoretical.Hierarchy.Advice.PrefixSecondLevel
import Theoretical.Hierarchy.Advice.PrefixZeroError

namespace NPOracle.TodaExistential.Timed

open PrefixSearch BitOracleCount

variable {L : List Bool → Prop}

theorem verified_search (h : InBPPNPBatch parityLanguage) {R : PrefixSearch.Task}
    (d : R.Defines L) (v : Verifiable R) : RestartSAT L :=
  batch_restart h (Extension.certified d v)

theorem second_certificates (h : InBPPNPBatch parityLanguage)
    (lower : ∀ K, InPH K → InSigmaTwo K) (hl : InPH L) : PrefixSearch.Certified L := by
  have alg := bpp_np_iff_sat.mp (batch_upper (batch_ph h hl))
  exact SecondLevel.certificates (lower _ (sat_bpp_in_ph (answer_bpp alg)))

/-- The search step of H2. The downward inclusion is the remaining
uniform second-level obligation. Neither an extension oracle nor a
separate certificate selection procedure is assumed. -/
theorem second_restart (h : InBPPNPBatch parityLanguage)
    (lower : ∀ K, InPH K → InSigmaTwo K) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = RestartSAT ∧
    RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := by
  have sigma : InPH = InSigmaTwo :=
    funext fun K => propext ⟨lower K,sigma_two_ph⟩
  have pi : InPH = InPiTwo := by
    funext K
    refine propext ⟨fun hk => ?_,pi_two_ph⟩
    exact lower _ (sat_bpp_in_ph (bpp_neg (bpp_np_iff_sat.mp (batch_upper (batch_ph h hk)))))
  obtain ⟨restart,batch,full⟩ := restart_iff_ph h (fun _ => second_certificates h lower)
  exact ⟨sigma,sigma.symm.trans pi,pi.symm.trans restart,batch,full⟩

end NPOracle.TodaExistential.Timed
