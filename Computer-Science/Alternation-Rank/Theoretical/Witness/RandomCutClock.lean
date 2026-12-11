import Theoretical.Witness.RandomCutClockModel
import Theoretical.Witness.RandomCutSampling
import Theoretical.Rank.RankFirstClock
import Paper.ScoreCompare
import Theoretical.Hierarchy.Advice.CountDigitOutput

namespace NPOracle.RandomCutSampling

open BitEmit ProjectionBucket RankTruncation

variable {b t d r : Nat}

private theorem select_bit (size : d+r = 2^b) (pos : 0 < d) (xs : Fin t → Transcript b)
    (j : Nat) :
    firstHit (fun i => decide (binaryValue (xs i) < d))
      (fun i => (binaryValue (xs i)).testBit j) false =
    ((FairSampling.first (fun i => binaryBlock size (xs i))).getD ⟨0,pos⟩).val.testBit j := by
  rw [firstHit_eq (fun x => (binaryValue x).testBit j) (fun x => ¬binaryValue x < d) xs
    _ _ _ (fun i => by simp) (fun _ _ => rfl)]
  induction t with
  | zero => simp [first,FairSampling.first]
  | succ t ih =>
    rw [List.ofFn_succ,FairSampling.first]
    by_cases h : binaryValue (xs 0) < d
    · simp [first,binaryBlock,h]
    · have e : ∃ i, binaryBlock size (xs 0) = Sum.inr i := by simp [binaryBlock,h]
      obtain ⟨i,hi⟩ := e
      rw [hi]
      simpa [first,Nat.le_of_not_gt h,Fin.tail_def] using ih (fun i => xs i.succ)

private theorem low {n : Nat} (x : Transcript n) :
    (List.ofFn x).reverse = lowBits n (binaryValue x) := by
  apply List.ext_getElem
  · simp [lowBits]
  intro i hi _
  have h := CountDigit.decoded (List.ofFn x) i
  rw [BitOracleCount.decode_transcript,List.getElem?_eq_getElem hi] at h
  simpa [lowBits] using h.symm

section
variable {X : Type} {s : X → List Bool} {b t d r : X → Nat}

private theorem blocks (hb : Counts s b)
    (x : ∀ a, Transcript (t a * b a)) (hx : Writes s (fun a => List.ofFn (x a))) :
    Writes (rowInput s t) (fun z => lowBits (b z.1) (binaryValue (block (x z.1) z.2))) := by
  let n := fun z : Rows t => b z.1
  have data : Writes (rowInput s t) (fun z => List.ofFn (block (x z.1) z.2)) := by
    apply Writes.digits (hb.row t)
    have k := (Counts.column _ n).add (((hb.row t).row n).mul ((Counts.column s t).row n))
    exact Tests.digit (f := fun z : Rows n => x z.1.1) ((hx.row t).row n)
      (fun z => finProdFinEquiv (z.1.2,z.2)) k
  exact (data.map BitEmit.reverse).eq fun _ => low _

theorem sample_writer (hb : Counts s b) (ht : Counts s t)
    (hd : Writes s (fun a => lowBits (b a+1) (d a)))
    (size : ∀ a, d a + r a = 2 ^ b a) (pos : ∀ a, 0 < d a)
    (x : ∀ a, Transcript (t a * b a)) (hx : Writes s (fun a => List.ofFn (x a))) :
    Writes s (fun a => lowBits (b a)
      (sample (binaryBlock (size a)) ⟨0,pos a⟩ (t a) (x a)).val) := by
  have data := blocks hb x hx
  let hit := fun a (i : Fin (t a)) => decide (binaryValue (block (x a) i) < d a)
  have flags : Writes s (fun a => List.ofFn (hit a)) := by
    apply Writes.digits ht
    have wide := lowBits_resize ((hb.add (Counts.constant _ 1)).row t) data
      (fun z => binary_bound _)
    apply lowBits_lt wide (hd.row t)
    · intro z
      exact (binary_bound _).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    · intro z
      have := size z.1
      have := pos z.1
      rw [pow_succ]
      omega
  unfold lowBits
  apply Writes.digits hb
  let m := fun z : Rows b => t z.1
  let ans := fun z : Rows b => fun i : Fin (m z) => (binaryValue (block (x z.1) i)).testBit z.2.val
  have vals : Writes (rowInput s b) (fun z => List.ofFn (ans z)) := by
    apply Writes.digits (ht.row b)
    have ys := blocks (t := m) (hb.row b) (fun z => x z.1) (hx.row b)
    exact low_digit ys (fun z => z.1.2) ((Counts.column s b).row m)
  refine (firstHit_writer (ht.row b) (fun z => hit z.1) ans (flags.row b) vals
    (Tests.fixed _ false)).same fun z => ?_
  exact select_bit (size z.1) (pos z.1) (block (x z.1)) z.2.val

end
end NPOracle.RandomCutSampling
