import Theoretical.Hierarchy.Toda.TodaSharpDigits
import Theoretical.Hierarchy.Toda.TodaSharpBits

namespace NPOracle.AdaptiveBit

open BitOracleTime BitOracleReplay BitQuerySubstitution BitEmit SATQueryCertificate
  TodaExistential.Timed RawSATBatch Polynomial

theorem combine {L : List Bool → Prop} (h : BPPWithSAT L) {g : List Bool → Bool}
    (hg : Tests id g) (F : Bool → Bool → Bool) :
    BPPWithSAT (fun w => F (g w) (characteristic L w) = true) := by
  obtain ⟨M,c,t,works⟩ := h
  choose out run err using works
  let T := Σ w : List Bool, Transcript (c.eval w.length)
  let src := fun a : T => beforeInput a.1 a.2
  have hw := (read_frame (s := src) (w := fun a => a.1) (r := fun a => List.ofFn a.2)
    (Writes.input src)).1
  have head : Writes src (fun a => [g a.1]) := hw.after (hg.reindex (fun a : T => a.1))
  let pred := fun x y => some (F x y)
  let ans := fun a : T => F (g a.1) (out a.1 a.2)
  have len (a : T) : (src a).length = (X + 1 + X + c : Polynomial Nat).eval a.1.length := by
    simp only [src,beforeInput,frame,List.length_append,ThresholdEncoding.unary_length,
      List.length_ofFn,eval_add,eval_X,eval_one]
  have time (a : T) : Returns (BitOracleTag.machine M pred) answerBit
      (g a.1 :: src a) [ans a] ((t+2).eval a.1.length) := by
    rw [eval_add,eval_ofNat]
    exact BitOracleTag.run M pred (g a.1) answerBit (r := out a.1 a.2) (run a.1 a.2)
  obtain ⟨A,p,hr⟩ := (head.append (Writes.input src)).thenOracle (n := fun a => a.1.length)
    (z := fun a => [ans a]) _ _ len time
  refine ⟨A,c,p,fun w => ⟨fun r => ans ⟨w,r⟩,fun r => hr ⟨w,r⟩,?_⟩⟩
  refine (Nat.mul_le_mul_left _ (eventCount_mono ?_)).trans (err w)
  intro r bad ok
  apply bad
  refine (congrArg (F (g w)) ok).trans ?_
  exact Bool.eq_iff_iff.mpr (@decide_eq_true_iff _ (Classical.propDecidable _)).symm

end NPOracle.AdaptiveBit

namespace NPOracle.TodaExistential.Timed.CountAccess

open BitEmit BitOracleTime BitOracleReplay BitOracleCount

theorem stream_bpp {f : List Bool → Nat} (h : BPPWithSAT (bit f)) (p : Polynomial Nat) :
    BPPWithSAT (stream p f) := by
  have input := Writes.input (id : List Bool → List Bool)
  have tail : Writes id (fun q : List Bool => q.tail) :=
    (input.drop (Counts.constant _ 1)).eq fun q => by simp
  have htail : BPPWithSAT (fun q => bit f q.tail) := by
    obtain ⟨G,hG⟩ := tail
    have eq : (fun q => bit f q.tail) = fun q => bit f (G.generate q) :=
      funext fun q => congrArg (bit f) (hG q).symm
    rw [eq]
    exact AdaptiveBit.preimage h G
  obtain ⟨i,w⟩ := read tail
  let control := fun q : List Bool =>
    if q.headD false then decide (index q.tail < p.eval (argument q.tail).length) else false
  have hc : Tests id control := by
    refine (Writes.branch input.head (i.lt (w.length.eval p)) (Writes.fixed _ [false])).eq fun q => ?_
    cases e : q.headD false <;> simp only [control,id_eq,e] <;> simp
  have data := AdaptiveBit.combine htail input.head.not Bool.and
  have both := AdaptiveBit.combine data hc Bool.or
  have eq : stream p f = fun q =>
      (control q || characteristic (fun w => (!w.headD false && characteristic
        (fun v => bit f v.tail) w) = true) q) = true := by
    funext q
    apply propext
    by_cases he : bit f q.tail <;> cases e : q.headD false <;>
      simp only [stream,control,e,characteristic] <;> simp [he]
  rw [eq]
  exact both

end NPOracle.TodaExistential.Timed.CountAccess
