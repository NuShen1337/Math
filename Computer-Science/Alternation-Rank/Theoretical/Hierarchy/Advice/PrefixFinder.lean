import Theoretical.Hierarchy.Advice.PrefixPacket

namespace NPOracle.PrefixSearch.Loop

open BitOracleTime BitQuerySubstitution RawSATBatch ThresholdEncoding SATQueryCertificate
  TodaExistential.Timed

noncomputable section

variable (P : Tester) (R : Task) {L : List Bool → Prop}

theorem output_eq (w : List Bool) (t : Transcript (P.coins.eval (R.size w))) :
    output P R w t = frame (frame w (candidate P R w t)) [] := by
  have len : (candidate P R w t).length = R.width w := (R.tree_size w _).1
  have field : (frame w (candidate P R w t)).length = R.size w := by
    simp only [frame,List.length_append,unary_length,len,Task.size]
  rw [frame,field]
  simp only [frame,output,header,List.append_nil,List.append_assoc]

theorem finds (runs : P.Runs) (reliable : P.Reliable R L) :
    ∃ (M : Machine) (time : Polynomial Nat), Finds R M (P.randomBits R) time := by
  obtain ⟨g,hg⟩ := prepare_writer P R
  refine ⟨joined g (machine P.machine),combined P R g,⟨(fun h => by cases h), (fun h => by cases h)⟩,fun w => ?_⟩
  rw [coin_eval]
  refine ⟨candidate P R w,fun t => ?_,fun t => (R.tree_size w _).1,?_⟩
  · let a : Inputs P R := ⟨w,t⟩
    rw [← output_eq]
    have full := join g (machine P.machine) (original P R a) (formatted P R a)
      (output P R w t) (time P R w) (hg a) (run P R w t runs)
    rw [← combined_eq P R g a] at full
    exact full
  · refine (Nat.mul_le_mul_left _ (eventCount_mono ?_)).trans (reliable w).2
    intro t wrong
    change (if R.check w (candidate P R w t) then (candidate P R w t).head? else none) = none
    rw [ite_eq_right_iff]
    exact fun good => False.elim (wrong good)

theorem search (h : InBPPNPBatch BitOracleCount.parityLanguage)
    (hp : InPH R.extendible) (d : R.Defines L) :
    ∃ (M : Machine) (coins time : Polynomial Nat), Finds R M coins time := by
  obtain ⟨A,r,_,ok⟩ := Tester.of_batch_parity R h hp d
  obtain ⟨M,p,hM⟩ := finds A R r ok
  exact ⟨M,A.randomBits R,p,hM⟩

end

end NPOracle.PrefixSearch.Loop
