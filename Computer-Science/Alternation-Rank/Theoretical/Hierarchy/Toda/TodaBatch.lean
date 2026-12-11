import Theoretical.Hierarchy.Toda.TodaBatchModel
import Theoretical.Hierarchy.Toda.TodaH1
import Theoretical.Machines.BitOracle.BitBatchSubstitution

namespace NPOracle.TodaExistential.Timed

open BitOracleTime BitQuerySubstitution BitOracleReplay RawSATBatch Polynomial
  SATQueryCertificate BitOracleCount

theorem translate_batch (A : PolynomialSATBatchDecision) (G : Generator) :
    ∃ (B : Machine) (time : Polynomial Nat),
      ∀ (w : List Bool) (r : Transcript (A.coins.eval w.length)) (O : List Bool → Bool),
        TracedReturns B O (beforeInput w r) [A.output (O ∘ G.generate) w r]
          (time.eval w.length) ((A.batch w r).map G.generate) := by
  let M := GeneratedBitQuery.machine G
  let p := GeneratedBitQuery.time G
  let size := X + 1 + X + A.coins
  let time := clock A.machine size A.time p
  have each (w : List Bool) (r : Transcript (A.coins.eval w.length)) (O : List Bool → Bool) :
      TracedReturns (substitute A.machine M) O (beforeInput w r) [A.output (O ∘ G.generate) w r]
        (time.eval w.length) ((A.batch w r).map G.generate) := by
    have ans : TracedAnswers M O G.generate p := GeneratedBitQuery.traced G O
    apply replay_trace (M := A.machine) (inputSize := size) (p := A.time) (n := w.length) ans
    · simp only [size,beforeInput,frame,List.length_append,ThresholdEncoding.unary_length,
        List.length_ofFn,eval_add,eval_X,eval_one]
    · exact A.runs (O ∘ G.generate) w r
  exact ⟨substitute A.machine M,time,
    each⟩

/-- The same fixed batch works for every oracle, including ones which
disagree with SAT on the range of the reduction. -/
theorem batch_np_iff_sat {L : List Bool → Prop} : InBPPNPBatch L ↔ BPPWithSATBatch L := by
  constructor
  · rintro ⟨K,hK,A,err⟩
    obtain ⟨G,hG⟩ := sat_reduction hK
    obtain ⟨B,t,runs⟩ := translate_batch A G
    have equiv : answerBit ∘ G.generate = characteristic K := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply,answerBit,characteristic,decide_eq_true_eq,hG]
    let D : PolynomialSATBatchDecision :=
      ⟨B,A.coins,t,fun w r => (A.batch w r).map G.generate,
        fun O w r => A.output (O ∘ G.generate) w r,fun O w r => runs w r O⟩
    refine ⟨D,fun w => ?_⟩
    change 3 * eventCount (Transcript (A.coins.eval w.length))
      (fun r => A.output (answerBit ∘ G.generate) w r ≠ characteristic L w) ≤ _
    rw [equiv]
    exact err w
  · rintro ⟨A,h⟩
    exact ⟨_,sat_in_np,A,h⟩

theorem batch_upper {L : List Bool → Prop} (h : InBPPNPBatch L) : InBPPNP L :=
  bpp_np_iff_sat.mpr (batch_inclusion L (batch_np_iff_sat.mp h))

theorem batch_ph (h : InBPPNPBatch parityLanguage) {L : List Bool → Prop}
    (hl : InPH L) : InBPPNPBatch L :=
  batch_np_iff_sat.mpr (RandomQuery.batch_closed L parityLanguage (random_parity hl) (batch_np_iff_sat.mp h))

theorem batch_equalities (h : InBPPNPBatch parityLanguage) :
    InPH = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := by
  have first : InPH = InBPPNPBatch :=
    funext fun L => propext ⟨batch_ph h,
      fun hl => sat_bpp_in_ph (bpp_np_iff_sat.mp (batch_upper hl))⟩
  exact ⟨first, first.symm.trans (h1_all_lengths (batch_upper h)).1⟩

theorem batch_eventual (h : BitOracleFinite.EventuallyBatch parityLanguage) :
    InPH = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP :=
  batch_equalities (batch_np_iff_sat.mpr ((BitOracleFinite.batch_iff _).mp h))

end NPOracle.TodaExistential.Timed
