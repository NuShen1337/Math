import Paper.NegativeMajority
import Paper.NegativePPBits
import Theoretical.Rank.RankBatchClock

namespace NPOracle.NegativeSharp

open BitEmit BitOracleCount TodaExistential.Timed SATQueryCertificate RawSATBatch RankTruncation

theorem fields {X : Type} {s u : X → List Bool} (hu : Writes s u) :
    Writes s (fun x => instanceWord (u x)) ∧ Writes s (fun x => cutWord (u x)) ∧
    Tests s (fun x => decide (u x = frame (instanceWord (u x)) (cutWord (u x)))) := by
  obtain ⟨i,data⟩ := CountAccess.read hu
  have a := data.take i
  have b := data.drop i
  exact ⟨a,b,hu.equalWord (a.pair b)⟩

private theorem pp_intro {L : List Bool → Prop} {n : Nat → Nat}
    (poly : ∃ p : Polynomial Nat, n = p.eval)
    (f : (w : List Bool) → Transcript (n w.length) → Bool)
    (clock : Tests (TodaVote.source (n := fun w => n w.length)) (fun z => f z.1 z.2))
    (correct : ∀ w, L w ↔ Fintype.card (Transcript (n w.length)) <
      2 * eventCount _ (fun x => f w x = true)) : InPP L := by
  obtain ⟨p,rfl⟩ := poly
  exact ⟨p,f,clock,correct⟩

theorem threshold_pp (D : Output) (U : Uniform D) : InPP (threshold D) := by
  obtain ⟨input,cut,_⟩ := fields (Writes.input (id : List Bool → List Bool))
  obtain ⟨p,fit⟩ := ((U.width.pull instanceWord input).add cut.length).bound
  have left (w : List Bool) : D.width (instanceWord w) ≤ p.eval w.length :=
    (Nat.le_add_right _ _).trans (fit w)
  have right (w : List Bool) : (cutWord w).length ≤ p.eval w.length :=
    (Nat.le_add_left _ _).trans (fit w)
  let good := fun w => decide (w = frame (instanceWord w) (cutWord w))
  let f := fun (w : List Bool) (x : Transcript (p.eval w.length)) =>
    test D (instanceWord w) (binaryValue x)
  let run := fun (w : List Bool) (x : Transcript (p.eval w.length+1)) =>
    good w && majorityTest (f w) (decode (cutWord w)) x
  refine pp_intro (n := fun i => p.eval i + 1) (add_coin p) run ?_ ?_
  · let A := TodaVote.Inputs (fun w => p.eval w.length + 1)
    let s := fun z : A => beforeInput z.1 z.2
    obtain ⟨hw,hx⟩ := read_frame (s := s) (w := Sigma.fst) (r := fun z => List.ofFn z.2)
      (Writes.input s)
    obtain ⟨hi,hk,ok⟩ := fields hw
    have n := hw.length.eval p
    let v := fun z : A => sampleTape z.2
    have hv := sample_writer n (fun z => z.2) hx
    have coin := Tests.digit (f := fun z : A => z.2) hx (fun z => Fin.last (p.eval z.1.length)) n
    have flip := writer D U hi n (fun z => left z.1) v hv
    obtain ⟨zero,ge⟩ := increment_compare n v hv hk (fun z => right z.1)
    exact ok.and (zero.or (coin.cond flip ge))
  · intro w
    by_cases h : w = frame (instanceWord w) (cutWord w)
    · have hk := (decode_bound (cutWord w)).le.trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (right w))
      rw [threshold,and_iff_right h]
      have g : good w = true := decide_eq_true h
      simp only [run,g,Bool.true_and]
      rw [majority_iff _ hk]
      exact (congrArg (decode (cutWord w) ≤ ·) (multiplicity D _ _ (left w)).symm).to_iff
    · have g : good w = false := decide_eq_false h
      have bad : ¬threshold D w := fun hw => h hw.1
      simp [bad,run,g,eventCount]

end NPOracle.NegativeSharp
