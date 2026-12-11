import Theoretical.Hierarchy.Toda.TodaSecondLevel
import Theoretical.Machines.BitOracle.BitOracleTag
import Theoretical.Hierarchy.Advice.RandomQueryError

namespace NPOracle.TodaExistential.Timed

open Polynomial SATQueryCertificate BitEmit BitOracleTime BitOracleReplay
  BitQuerySubstitution RawSATBatch BinaryResidue

private theorem tail_bound (w : List Bool) : w.tail.length ≤ w.length := by
  simp

private theorem available (p : Polynomial Nat) (w : List Bool) :
    p.eval w.tail.length ≤ p.eval w.length :=
  nat_polynomial_eval_monotone p (tail_bound w)

private abbrev Inputs (p : Polynomial Nat) := Σ w : List Bool, Transcript (p.eval w.length)

private def src (p : Polynomial Nat) (a : Inputs p) := beforeInput a.1 a.2

private def query (p : Polynomial Nat) (a : Inputs p) :=
  a.1.headD false :: beforeInput a.1.tail (padCoinPrefix (available p a.1) a.2)

private theorem prepare (p : Polynomial Nat) : Writes (src p) (query p) := by
  obtain ⟨hw,ht⟩ := read_frame (w := fun a : Inputs p => a.1) (r := fun a => List.ofFn a.2)
    (Writes.input (src p))
  have htail : Writes (src p) (fun a => a.1.tail) :=
    (hw.drop (Counts.constant _ 1)).eq (fun a => by simp)
  have coins : Writes (src p) (fun a => List.ofFn (padCoinPrefix (available p a.1) a.2)) := by
    refine (ht.take (htail.length.eval p)).eq fun a => ?_
    obtain ⟨v,hv⟩ := RandomQuery.split_reserved (available p a.1) a.2
    rw [hv]
    exact List.take_left' List.length_ofFn
  exact hw.head.append ((htail.length.unary.append htail).append coins)

private theorem answer_bit (L : List Bool → Prop) (w : List Bool) :
    characteristic (answerLanguage L) w = (w.headD false == characteristic L w.tail) := by
  apply Bool.eq_iff_iff.mpr
  simp [characteristic,answerLanguage]

/-- A guessed answer in front of the input can be tested by the same
randomized SAT computation. Padding its tape leaves the error unchanged. -/
theorem answer_bpp {L : List Bool → Prop} (h : BPPWithSAT L) : BPPWithSAT (answerLanguage L) := by
  obtain ⟨M,p,t,works⟩ := h
  choose out run err using works
  let f := fun b r : Bool => some (b == r)
  let z := fun a : Inputs p => a.1.headD false == out a.1.tail (padCoinPrefix (available p a.1) a.2)
  have size (a : Inputs p) : (src p a).length =
      (X + 1 + X + p : Polynomial Nat).eval a.1.length := by
    simp only [src,beforeInput,frame,List.length_append,List.length_ofFn,
      ThresholdEncoding.unary_length,eval_add,eval_X,eval_one]
  have hrun (a : Inputs p) : Returns (BitOracleTag.machine M f) answerBit
      (query p a) [z a] ((t+2).eval a.1.length) := by
    have hr := BitOracleTag.run M f (a.1.headD false) answerBit
      (r := out a.1.tail (padCoinPrefix (available p a.1) a.2))
      (run a.1.tail (padCoinPrefix (available p a.1) a.2))
    rw [eval_add,eval_ofNat]
    exact hr.weaken (Nat.add_le_add_right (available t a.1) _)
  obtain ⟨A,clock,ha⟩ := (prepare p).thenOracle (n := fun a => a.1.length)
    (z := fun a => [z a]) _ _ size hrun
  refine ⟨A,p,clock,fun w => ⟨fun r => z ⟨w,r⟩,fun r => ha ⟨w,r⟩,?_⟩⟩
  have bound := RandomQuery.prefix_bound (available p w) _ _ (err w.tail)
  refine (Nat.mul_le_mul_left _ (eventCount_mono ?_)).trans bound
  intro r wrong ok
  apply wrong
  exact (congrArg (fun bit => w.headD false == bit) ok).trans (answer_bit L w).symm

end NPOracle.TodaExistential.Timed
