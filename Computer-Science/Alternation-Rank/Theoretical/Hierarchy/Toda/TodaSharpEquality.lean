import Theoretical.Hierarchy.Toda.TodaVoteTrace
import Theoretical.Hierarchy.Toda.TodaSharp

namespace NPOracle.TodaExistential.Timed

open Polynomial BitEmit BitOracleTime RawSATBatch TodaVote

/-- Toda's inclusion with one call. The query log is exactly [w],
and the whole canonical reply is read within the same polynomial clock. -/
theorem ph_single_count {L : List Bool → Prop} (h : InPH L) :
    ∃ f, InSharpP f ∧ ∃ (M : BitValueOracleTime.Machine) (p : Polynomial Nat),
      ∀ w : List Bool, ∃ d : M.Config,
        TraceWithin (M.step (CountAccess.reply f)) (CountAccess.asked M)
          (Turing.initList M.toFinTM2 (w.map M.inputAlphabet.symm)) d (p.eval w.length) [w] ∧
        w.length ≤ p.eval w.length ∧ d.l = none ∧
        (d.stk M.k₁).map M.outputAlphabet = [characteristic L w] := by
  obtain ⟨f,hf,b,hb⟩ := one_count (random_parity h)
  obtain ⟨width,fit⟩ := CountAccess.width_exists hf
  obtain ⟨G,hG⟩ := (Writes.input (id : List Bool → List Bool)).length.eval b
  let A := timedGenerator G
  let M := Output.machine A.tm A.inputAlphabet
  let p := X + (1+G.clock+(width+1+(b+1)))
  refine ⟨f,hf,M,p,fun w => ?_⟩
  let marks := (G.generate w).map A.outputAlphabet.symm
  obtain ⟨d,r,halt,out⟩ := Output.trace A.tm A.inputAlphabet (CountAccess.reply f) w marks
    (G.clock.eval w.length) (A.outputsFun w)
  have len : marks.length = b.eval w.length := by
    unfold marks
    rw [List.length_map,
      show G.generate w = List.replicate (b.eval w.length) true from hG w,List.length_replicate]
  have size : (CountAccess.reply f w).length ≤ width.eval w.length := CountAccess.reply_length fit w
  have dec : BitOracleCount.decode (CountAccess.reply f w) = f w :=
    BitOracleCount.decode_count _ _ (Nat.size_le.mp le_rfl)
  rw [dec,len,hb] at out
  refine ⟨d,r.widen ?_,?_,halt,(List.map_id _).trans out⟩
  · simp only [p,eval_add,eval_X,eval_one,len]
    omega
  · simp only [p,eval_add,eval_X]
    exact Nat.le_add_right _ _

theorem ph_sharp {L : List Bool → Prop} (h : InPH L) : InPSharpP L := by
  obtain ⟨f,hf,M,p,run⟩ := ph_single_count h
  refine ⟨f,hf,M,p,fun w => ?_⟩
  obtain ⟨d,tr,len,halt,out⟩ := run w
  exact ⟨d,[w],tr,by simpa using len,halt,out⟩

theorem h1_count_equality (h : EventuallyExactNP TodaCountLift.exactCount) :
    InPSharpP = InPH := by
  funext L
  exact propext ⟨sharp_p_ph h,ph_sharp⟩

theorem h1_exact (h : EventuallyExactNP TodaCountLift.exactCount) :
    InPSharpP = InPH ∧ InPH = InBPPNP ∧ InBPPNP = InSigmaThree ∧ InSigmaThree = InPiThree :=
  ⟨h1_count_equality h,h1_np (.inl h)⟩

end NPOracle.TodaExistential.Timed
