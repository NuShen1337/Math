import Theoretical.Hierarchy.Advice.PrefixZeroErrorModel
import Theoretical.Hierarchy.Advice.PrefixRetry
import Theoretical.Hierarchy.Advice.PrefixFinder
import Theoretical.Machines.BitOracle.BitOracleSequence
import Theoretical.Machines.BitOracle.BitOracleCountLowBit

namespace NPOracle.PrefixSearch

open BitOracleTime BitQuerySubstitution RawSATBatch SATQueryCertificate
  TodaExistential.Timed Polynomial
open BitOracleCount (decode lowBit lowTime low_run)

variable {L : List Bool → Prop}

theorem checked_verdict {R : Task} (h : R.Defines L) {w c : List Bool}
    (hc : c.length = R.width w) :
    verdict R w c = if R.check w c then some (characteristic L w) else none := by
  unfold verdict
  split
  · rw [(h w).2 c hc (by assumption)]
  · rfl

/-- The output header is charged for the actual handoff, including
the bit specifying the direction of the certificate. -/
theorem verify_candidate {R : Task} (h : R.Defines L) (hv : Verifiable R)
    {M : Machine} {p q : Polynomial Nat} (finder : Finds R M p q) : RestartSAT L := by
  obtain ⟨B,r,hr⟩ := hv
  obtain ⟨sep,produce⟩ := finder
  let size := Loop.reqSize R + 1 + Loop.reqSize R
  let time := q + r + C 2 * size + C 4
  refine ⟨BitOracleSequence.sequence M B,p,time,fun w => ?_⟩
  obtain ⟨c,runs,width,bad⟩ := produce w
  refine ⟨fun t => verdict R w (c t),fun t => ?_,fun t => ?_,?_⟩
  · have seq := BitOracleSequence.run M B answerBit sep (runs t) (hr w _ (width t))
    have len : (frame w (c t)).length = R.size w := by
      simp only [frame,List.length_append,ThresholdEncoding.unary_length,width,Task.size]
    have eq : (frame (frame w (c t)) []).length = size.eval w.length := by
      rw [frame,List.append_nil,List.length_append,ThresholdEncoding.unary_length,len]
      simp only [size,eval_add,eval_one,Loop.req_eval]
    rw [eq] at seq
    simpa only [time,eval_add,eval_mul,eval_C] using seq
  · simp only [checked_verdict h (width t)]
    split <;> simp
  · refine (Nat.mul_le_mul_left _ (eventCount_mono ?_)).trans bad
    intro t none
    simp only [checked_verdict h (width t)] at none
    intro ok
    simp [ok] at none

theorem batch_restart (h : InBPPNPBatch BitOracleCount.parityLanguage) (d : Certified L) :
    RestartSAT L := by
  obtain ⟨R,defn,verify,ph⟩ := d
  obtain ⟨M,p,q,finder⟩ := Loop.search R h ph defn
  exact verify_candidate defn verify finder

theorem restart_runs (h : RestartSAT L) :
    ∃ (M : Machine) (coins time : Polynomial Nat), ∀ w : List Bool,
      ∃ result : Transcript (coins.eval w.length) → Option Bool,
        (∀ t, Returns M answerBit (beforeInput w t) (result t).toList (time.eval w.length)) ∧
        ExpectedAtMost result (3/2) ∧
        ∀ k t, retry result k t = none ∨ retry result k t = some (characteristic L w) := by
  obtain ⟨M,p,q,hM⟩ := h
  refine ⟨M,p,q,fun w => ?_⟩
  obtain ⟨result,run,safe,err⟩ := hM w
  exact ⟨result,run,expected_attempts _ err,retry_safe _ _ safe⟩

/-- Return false on a retry. A wrong output can occur only on one of
the original retry tapes. -/
theorem restart_bounded (h : RestartSAT L) : InBPPNP L := by
  obtain ⟨M,p,q,hM⟩ := h
  apply bpp_np_iff_sat.mpr
  refine ⟨lowBit M,p,lowTime M p q,fun w => ?_⟩
  obtain ⟨result,run,safe,err⟩ := hM w
  refine ⟨fun t => decode (result t).toList % 2 == 1,
    fun t => low_run M answerBit p q w t _ (run t),?_⟩
  refine (Nat.mul_le_mul_left _ (eventCount_mono ?_)).trans err
  intro t wrong
  rcases safe t with none | correct
  · exact none
  · simp only [correct] at wrong
    cases e : characteristic L w <;> rw [e] at wrong <;> exact False.elim (wrong rfl)

theorem restart_ph (h : RestartSAT L) : InPH L :=
  sat_bpp_in_ph (bpp_np_iff_sat.mp (restart_bounded h))

theorem restart_iff_ph (h : InBPPNPBatch BitOracleCount.parityLanguage)
    (cert : ∀ K, InPH K → Certified K) :
    InPH = RestartSAT ∧ RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := by
  have eq : InPH = RestartSAT :=
    funext fun K => propext ⟨fun hk => batch_restart h (cert K hk),restart_ph⟩
  exact ⟨eq,eq.symm.trans (batch_equalities h).1,(batch_equalities h).2⟩

end NPOracle.PrefixSearch
