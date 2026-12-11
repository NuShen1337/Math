import Theoretical.Hierarchy.H2.H2RankLowerModel
import Theoretical.Hierarchy.H2.H2Closure
import Theoretical.Rank.RankTailLower
import Theoretical.Rank.RankClass
import Theoretical.Machines.BitOracle.NPProgramBatch
import Theoretical.Machines.Core.HistoryCompiler

namespace NPOracle.H2RankLower

open Polynomial BitOracleTime BitOracleReplay RawSATBatch TodaExistential.Timed
  BitOracleCount BitQuerySubstitution RankTruncation H2Lowness H2Closure

section Hardness

theorem parity_not_batch_of_ph_ne_sigma_two (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ InBPPNPBatch parityLanguage :=
  fun hb => hsep (h2_collapse hak hb).1

theorem parity_not_eventual_batch_of_ph_ne_sigma_two (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ BitOracleFinite.EventuallyBatch parityLanguage :=
  fun hb => parity_not_batch_of_ph_ne_sigma_two hak hsep
    (batch_np_iff_sat.mpr ((BitOracleFinite.batch_iff _).mp hb))

theorem parity_not_eventual_batch_np_of_ph_ne_sigma_two (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ EventuallyBatchNP parityLanguage :=
  fun hb => parity_not_batch_of_ph_ne_sigma_two hak hsep (eventually_batch_np_iff.mp hb)

theorem parity_not_small_of_ph_ne_sigma_two (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ OracleMachine.Small parityLanguage :=
  fun hs => parity_not_batch_of_ph_ne_sigma_two hak hsep ((OracleMachine.small_iff _).mp hs)

theorem parity_not_small_tail_of_ph_ne_sigma_two (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ OracleMachine.SmallTail parityLanguage :=
  fun hs => parity_not_batch_of_ph_ne_sigma_two hak hsep ((OracleMachine.small_tail_iff _).mp hs)

theorem parity_not_exact_batch_of_ph_ne_sigma_two (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ EventuallyExactNPBatch TodaCountLift.exactCount :=
  fun he => parity_not_batch_of_ph_ne_sigma_two hak hsep
    (eventually_exact_np_batch_implies_parity_batch he)

theorem parity_not_batch_of_ph_ne_sigma_three (hsep : InPH ≠ InSigmaThree) :
    ¬ InBPPNPBatch parityLanguage := by
  intro hb
  obtain ⟨e1, e2, e3, _, _⟩ := h2_collapse_unconditional_third hb
  exact hsep (e1.trans (e2.trans e3))

theorem parity_not_batch_of_ph_ne_bpp_np (hsep : InPH ≠ InBPPNP) :
    ¬ InBPPNPBatch parityLanguage := by
  intro hb
  obtain ⟨e1, e2, _, _, _⟩ := h2_collapse_unconditional_third hb
  exact hsep (e1.trans e2)

theorem parity_not_batch_of_ph_not_theta_three (hsep : ¬ ∀ L, InPH L → InThetaThree L) :
    ¬ InBPPNPBatch parityLanguage :=
  fun hb => hsep (fun _ => ph_in_theta_three hb)

theorem parity_not_batch_of_npsv (hn : InNPSVPoly parityLanguage)
    (hsep : InPH ≠ InSigmaTwo) : ¬ InBPPNPBatch parityLanguage :=
  fun hb => hsep (h2_collapse_npsv hb hn).1

theorem parity_not_batch_of_npmvt (hn : InNPMVtPoly parityLanguage)
    (hsep : InPH ≠ InSigmaTwo) : ¬ InBPPNPBatch parityLanguage :=
  fun hb => hsep (h2_collapse_npmvt hb hn).1

end Hardness

section FamilyLowerBounds

theorem parity_overflow_of_ph_ne_sigma_two {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) :=
  frequent_overflow D parityLanguage clock valid err
    (parity_not_batch_of_ph_ne_sigma_two hak hsep) p cut

theorem parity_global_of_ph_ne_sigma_two {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (fun t =>
        RankAtLeast (D w t).graph (D w t).output (topSystem (D w t).q) (p.eval w.length + 1)) :=
  frequent_global D parityLanguage clock valid err
    (parity_not_batch_of_ph_ne_sigma_two hak hsep) p cut

theorem parity_overflow_of_ph_ne_sigma_three {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : InPH ≠ InSigmaThree) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) :=
  frequent_overflow D parityLanguage clock valid err
    (parity_not_batch_of_ph_ne_sigma_three hsep) p cut

theorem parity_global_of_ph_ne_sigma_three {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : InPH ≠ InSigmaThree) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (fun t =>
        RankAtLeast (D w t).graph (D w t).output (topSystem (D w t).q) (p.eval w.length + 1)) :=
  frequent_global D parityLanguage clock valid err
    (parity_not_batch_of_ph_ne_sigma_three hsep) p cut

theorem parity_overflow_of_npsv {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hn : InNPSVPoly parityLanguage) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) :=
  frequent_overflow D parityLanguage clock valid err (parity_not_batch_of_npsv hn hsep) p cut

theorem parity_overflow_of_npmvt {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hn : InNPMVtPoly parityLanguage) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) :=
  frequent_overflow D parityLanguage clock valid err (parity_not_batch_of_npmvt hn hsep) p cut

end FamilyLowerBounds

section OracleMachineLowerBounds

theorem oracle_machine_frequent_overflow {c : Polynomial Nat} (M : OracleMachine.Inputs c.eval)
    {O : List Bool → Prop} (np : InNP O) (clock : OracleMachine.Clock M)
    (valid : OracleMachine.RespectsGraph M O) (L : List Bool → Prop)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic L w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬ InBPPNPBatch L) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length))
        (fun t => (M w t).reaches O (p.eval w.length + 1)) := by
  obtain ⟨D, hclk, hval, hout, hreach⟩ := OracleMachine.realization c M np clock valid
  obtain ⟨w, hlen, hbig⟩ := frequent_overflow D L hclk hval (by simpa only [hout] using err) hard p cut
  refine ⟨w, hlen, hbig.trans_le (le_of_eq (congrArg (6 * ·) (congrArg (eventCount _) ?_)))⟩
  funext t
  exact congrFun (hreach w t) (p.eval w.length + 1)

theorem oracle_machine_parity_overflow_of_ph_ne_sigma_two {c : Polynomial Nat}
    (M : OracleMachine.Inputs c.eval) {O : List Bool → Prop} (np : InNP O)
    (clock : OracleMachine.Clock M) (valid : OracleMachine.RespectsGraph M O)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length))
        (fun t => (M w t).reaches O (p.eval w.length + 1)) :=
  oracle_machine_frequent_overflow M np clock valid parityLanguage err
    (parity_not_batch_of_ph_ne_sigma_two hak hsep) p cut

theorem oracle_machine_parity_global_of_ph_ne_sigma_two {c : Polynomial Nat}
    (M : OracleMachine.Inputs c.eval) {O : List Bool → Prop} (np : InNP O)
    (clock : OracleMachine.Clock M) (valid : OracleMachine.RespectsGraph M O)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (fun t =>
        RankAtLeast (M w t).graph (M w t).output (topSystem (M w t).q) (p.eval w.length + 1)) := by
  obtain ⟨w, hlen, hbig⟩ :=
    oracle_machine_parity_overflow_of_ph_ne_sigma_two M np clock valid err hak hsep p cut
  refine ⟨w, hlen, hbig.trans_le (Nat.mul_le_mul_left _ (eventCount_mono fun t ht => ?_))⟩
  exact rank_monotone (fun _ _ _ => trivial) ht

end OracleMachineLowerBounds

section StepMachineLowerBounds

theorem step_machine_frequent_overflow (M : Machine) {c p : Polynomial Nat} (G : Graphs c p)
    (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (L : List Bool → Prop) (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬ InBPPNPBatch L) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) := by
  obtain ⟨D, hclk, hval, spec⟩ := compile_history M G O np signs valid
  have herr : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)) := by
    intro w
    have eq : actual D w = out w := funext fun t => (spec w t).2.2 _ (ran w t)
    rw [eq]; exact err w
  obtain ⟨w, hlen, hbig⟩ := frequent_overflow D L hclk hval herr hard budget cut
  refine ⟨w, hlen, hbig.trans_le (le_of_eq (congrArg (6 * ·) (congrArg (eventCount _) ?_)))⟩
  funext t
  exact propext ((spec w t).2.1 (budget.eval w.length + 1))

theorem step_machine_frequent_global (M : Machine) {c p : Polynomial Nat} (G : Graphs c p)
    (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (L : List Bool → Prop) (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬ InBPPNPBatch L) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepGlobalOverflow M G budget w) := by
  obtain ⟨w, hlen, hbig⟩ :=
    step_machine_frequent_overflow M G O np signs valid L out ran err hard budget cut
  refine ⟨w, hlen, hbig.trans_le (Nat.mul_le_mul_left _ (eventCount_mono fun t ht => ?_))⟩
  exact rank_monotone (fun _ _ _ => trivial) ht

/-- Main `§11.5` step-machine rank lower bound: under `ArvindKoblerNPMVLowness`
and `PH ≠ Σ₂^p`, every uniform `NP`-oracle machine deciding `parityLanguage`
with error `≤ 1/3` overflows every polynomial rank budget on more than `1/6`
of random tapes for infinitely many inputs. -/
theorem step_machine_parity_overflow_of_ph_ne_sigma_two (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) :=
  step_machine_frequent_overflow M G O np signs valid parityLanguage out ran err
    (parity_not_batch_of_ph_ne_sigma_two hak hsep) budget cut

theorem step_machine_parity_global_of_ph_ne_sigma_two (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepGlobalOverflow M G budget w) :=
  step_machine_frequent_global M G O np signs valid parityLanguage out ran err
    (parity_not_batch_of_ph_ne_sigma_two hak hsep) budget cut

/-- Unconditional `§11.5` step-machine rank lower bound under `PH ≠ Σ₃^p`. -/
theorem step_machine_parity_overflow_of_ph_ne_sigma_three (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : InPH ≠ InSigmaThree) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) :=
  step_machine_frequent_overflow M G O np signs valid parityLanguage out ran err
    (parity_not_batch_of_ph_ne_sigma_three hsep) budget cut

theorem step_machine_parity_global_of_ph_ne_sigma_three (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : InPH ≠ InSigmaThree) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepGlobalOverflow M G budget w) :=
  step_machine_frequent_global M G O np signs valid parityLanguage out ran err
    (parity_not_batch_of_ph_ne_sigma_three hsep) budget cut

/-- Unconditional `§11.5` step-machine rank lower bound under `PH ≠ BPP^{NP}`. -/
theorem step_machine_parity_overflow_of_ph_ne_bpp_np (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : InPH ≠ InBPPNP) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) :=
  step_machine_frequent_overflow M G O np signs valid parityLanguage out ran err
    (parity_not_batch_of_ph_ne_bpp_np hsep) budget cut

/-- Unconditional `§11.5` step-machine rank lower bound under `¬ (PH ⊆ Θ₃^p)`. -/
theorem step_machine_parity_overflow_of_ph_not_theta_three (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : ¬ ∀ L, InPH L → InThetaThree L) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) :=
  step_machine_frequent_overflow M G O np signs valid parityLanguage out ran err
    (parity_not_batch_of_ph_not_theta_three hsep) budget cut

theorem step_machine_parity_overflow_of_npsv (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hn : InNPSVPoly parityLanguage) (hsep : InPH ≠ InSigmaTwo)
    (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) :=
  step_machine_frequent_overflow M G O np signs valid parityLanguage out ran err
    (parity_not_batch_of_npsv hn hsep) budget cut

theorem step_machine_parity_overflow_of_npmvt (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hn : InNPMVtPoly parityLanguage) (hsep : InPH ≠ InSigmaTwo)
    (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) :=
  step_machine_frequent_overflow M G O np signs valid parityLanguage out ran err
    (parity_not_batch_of_npmvt hn hsep) budget cut

end StepMachineLowerBounds

end NPOracle.H2RankLower
