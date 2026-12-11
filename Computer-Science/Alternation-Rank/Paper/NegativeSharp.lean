import Paper.NegativeSharpModel
import Paper.ScoreCompare
import Theoretical.Hierarchy.Toda.TodaVoteSharp
import Theoretical.Hierarchy.Advice.CountDigitOutput

namespace NPOracle.NegativeSharp

open BitEmit ProjectionBucket TodaExistential.Timed BitOracleCount

theorem bits (n k : Nat) :
    (List.ofFn (binaryTranscript n k)).reverse = lowBits n k := by
  apply List.ext_getElem
  · simp [lowBits]
  intro i hi _
  have lt : i < n := by simpa using hi
  have h := CountDigit.decoded (List.ofFn (binaryTranscript n k)) i
  rw [decode_transcript,binaryValue_encode,Nat.testBit_mod_two_pow,decide_eq_true lt,
    Bool.true_and,List.getElem?_eq_getElem hi] at h
  simpa [lowBits] using h.symm

def codes (n : Nat) : Transcript n ≃ Fin (2 ^ n) where
  toFun x := ⟨binaryValue x,binary_bound x⟩
  invFun i := binaryTranscript n i.val
  left_inv := encode_binaryValue
  right_inv i := Fin.ext (by simp [binaryValue_encode, Nat.mod_eq_of_lt i.isLt])

variable (D : Output)

private theorem count (w : List Bool) (m : Nat) :
    (∑ i : Fin m, indicator (test D w i.val = true) 1) =
      prefixChanges (word D w) (min m (2 ^ D.width w - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    by_cases lt : m+1 < 2 ^ D.width w
    · rw [min_eq_left (by omega),min_eq_left (by omega),prefixChanges_succ]
      cases h : word D w m <;> cases k : word D w (m+1) <;> simp [test,indicator,lt,h,k]
    · rw [min_eq_right (by omega),min_eq_right (by omega)]
      simp [test,indicator,lt]

theorem multiplicity (w : List Bool) (n : Nat) (fit : D.width w ≤ n) :
    eventCount (Transcript n) (fun x => test D w (binaryValue x) = true) = flips D w := by
  rw [TodaVote.reindex (codes n) (p := fun x => test D w (binaryValue x) = true) (q := fun i => test D w i.val = true) (fun _ => Iff.rfl),
    TodaVote.total,count,min_eq_right (Nat.le_trans (Nat.sub_le _ _)
      (Nat.pow_le_pow_right (by decide) fit))]
  rfl

theorem writer (U : Uniform D) {X : Type} {s w : X → List Bool} {n : X → Nat}
    (hw : Writes s w) (hn : Counts s n) (fit : ∀ z, D.width (w z) ≤ n z)
    (x : ∀ z, Transcript (n z)) (hx : Writes s (fun z => List.ofFn (x z))) :
    Tests s (fun z => test D (w z) (binaryValue (x z))) := by
  let k := fun z => binaryValue (x z)
  have hq := U.width.pull w hw
  have hk : Writes s (fun z => lowBits (n z) (k z)) := by
    refine (hx.map BitEmit.reverse).eq fun z => ?_
    rw [← bits,show binaryTranscript (n z) (k z) = x z from encode_binaryValue _]
  have wide := hn.add (Counts.constant s 1)
  have bound (z) : k z < 2 ^ n z := binary_bound _
  have plus := sum_writer wide (lowBits_resize wide hk bound) (lowBits_of_counts wide (Counts.constant s 1))
  have next (z) : k z + 1 < 2 ^ (n z + 1) := by
    rw [pow_succ]
    have := bound z
    omega
  have check := lowBits_lt plus (two_pow_writer wide hq) next
    (fun z => Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (fit z)))
  have eval {m a : X → Nat} (ha : Writes s (fun z => lowBits (m z) (a z)))
      (le : ∀ z, a z < 2 ^ m z) : Tests s (fun z => word D (w z) (a z)) := by
    apply U.eval w (fun z => binaryTranscript _ (a z)) hw
    refine ((lowBits_resize hq ha le).map BitEmit.reverse).eq fun z => ?_
    rw [← bits,List.reverse_reverse]
  exact check.and ((eval hk bound).xor (eval plus next))

theorem sharp (U : Uniform D) : InSharpP (flips D) := by
  obtain ⟨p,fit⟩ := U.width.bound
  let n := fun w : List Bool => p.eval w.length
  let testWord := fun w (x : Transcript (n w)) => test D w (binaryValue x)
  have ht : Tests (TodaVote.source (n := n)) (fun z => testWord z.1 z.2) := by
    obtain ⟨hw,hx⟩ := read_frame (w := fun z : TodaVote.Inputs n => z.1)
      (r := fun z => List.ofFn z.2) (Writes.input (TodaVote.source (n := n)))
    exact writer D U hw (hw.length.eval p) (fun z => fit z.1) (fun z => z.2) hx
  have h := TodaVote.sharp_of_tests p n (fun _ => rfl) testWord ht
  exact Eq.mp (congrArg InSharpP (funext fun w => multiplicity D w (n w) (fit w))) h

theorem rank (w : List Bool) :
    IsRank (CompleteNegative (D.width w)) (D.eval w) (topSystem _) (flips D w) :=
  complete_negative_change_count _ _

end NPOracle.NegativeSharp
