import Theoretical.Hierarchy.Advice.AdviceTests
import Theoretical.Rank.RankBatchCompile
import Theoretical.Hierarchy.Toda.TodaBatch
import Theoretical.Machines.BitOracle.BitOracleFinite
import Theoretical.Hierarchy.Advice.RandomQueryError
import Theoretical.Witness.WitnessProbability

namespace NPOracle.ProjectionBucket

open BitEmit BitOracleTime RawSATBatch BinaryResidue Polynomial AdaptiveSATBlocks
  TodaExistential.Timed SATQueryCertificate

private theorem eventually_batch {O L : List Bool → Prop} (np : InNP O)
    (A : PolynomialSATBatchDecision) (cut : Nat)
    (err : ∀ w : List Bool, cut ≤ w.length →
      3 * eventCount (Transcript (A.coins.eval w.length))
        (fun t => A.output (characteristic O) w t ≠ characteristic L w) ≤
        Fintype.card (Transcript (A.coins.eval w.length))) : InBPPNPBatch L := by
  obtain ⟨G,hG⟩ := sat_reduction np
  obtain ⟨B,time,runs⟩ := translate_batch A G
  have equiv : answerBit ∘ G.generate = characteristic O := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,answerBit,characteristic,decide_eq_true_eq,hG]
  apply batch_np_iff_sat.mpr
  apply (BitOracleFinite.batch_iff L).mp
  refine ⟨cut,B,A.coins,time,fun w hw => ⟨fun t => (A.batch w t).map G.generate,
    fun P t => A.output (P ∘ G.generate) w t,fun P t => runs w t P,?_⟩⟩
  simp only [equiv]
  exact err w hw

theorem two_batches {d k : Nat → Nat} {O L : List Bool → Prop} (np : InNP O)
    (hk : ∃ p : Polynomial Nat, k = p.eval)
    (hd : Counts (id : List Bool → List Bool) (fun w => d w.length))
    (finish : ∀ n, Transcript (k n) → Transcript (k n) → Bool)
    (timed : ∀ {X : Type} {t : X → List Bool} (w : X → List Bool)
      (a b : ∀ x, Transcript (k (w x).length)), Writes t w →
      Writes t (fun x => List.ofFn (a x)) → Writes t (fun x => List.ofFn (b x)) →
      Tests t (fun x => finish (w x).length (a x) (b x)))
    (cut : Nat) (err : ∀ w : List Bool, cut ≤ w.length →
      let row := fun (s : Transcript (d w.length)) (b : Bool) (i : Fin (k w.length)) =>
        characteristic O (ThresholdEncoding.unary i.val ++ b :: beforeInput w s)
      3 * eventCount (Transcript (d w.length))
        (fun s => finish w.length (row s false) (row s true) ≠ characteristic L w) ≤
        Fintype.card (Transcript (d w.length))) : InBPPNPBatch L := by
  obtain ⟨p,rfl⟩ := hk
  obtain ⟨q,cap⟩ := unary_bound hd
  let slots := fun n => 2 * p.eval n
  let ask := fun (w : List Bool) (t : Transcript (q.eval w.length)) (i : Fin (slots w.length)) =>
    let z := finProdFinEquiv.symm i
    ThresholdEncoding.unary z.2.val ++ decide (z.1.val = 1) ::
      beforeInput w (padCoinPrefix (cap w.length) t)
  let merge := fun (w : List Bool) (_ : Transcript (q.eval w.length)) (r : Transcript (slots w.length)) =>
    finish w.length (readTable r 0) (readTable r 1)
  have spec : ∃ A, RankTruncation.Implements A q.eval slots ask merge := by
    refine RankTruncation.assemble ⟨q,rfl⟩ ⟨2*p,by funext n; simp [slots]⟩ ask merge ?_ ?_
    · intro X s w t i hw ht hi
      have tape := prefix_writer (hd.pull w hw) (fun x => cap (w x).length) t ht
      have size := hw.length.eval p
      have side := (Counts.prodLeft (i := i) hi size).equal (Counts.constant _ 1)
      have index := Counts.prodRight (i := i) hi size
      exact index.unary.append (Writes.append side (hw.pair tape))
    · intro X s w t ans hw ht ha
      have size := hw.length.eval p
      exact timed w _ _ hw
        (Writes.subrow (bits := ans) size ha (fun _ => 0) (Counts.constant _ 0))
        (Writes.subrow (bits := ans) size ha (fun _ => 1) (Counts.constant _ 1))
  obtain ⟨A,_,impl⟩ := spec
  apply eventually_batch np A cut
  intro w hw
  obtain ⟨e,he⟩ := impl w
  let row := fun (s : Transcript (d w.length)) (b : Bool) (i : Fin (p.eval w.length)) =>
    characteristic O (ThresholdEncoding.unary i.val ++ b :: beforeInput w s)
  let bad := fun t => let s := padCoinPrefix (cap w.length) t
                      finish w.length (row s false) (row s true) ≠ characteristic L w
  have same : (fun t => A.output (characteristic O) w t ≠ characteristic L w) =
      fun t => bad (e t) := by
    funext t
    rw [(he t).2]
    have eq (j : Fin 2) : readTable (fun i => characteristic O (ask w (e t) i)) j =
        row (padCoinPrefix (cap w.length) (e t)) (decide (j.val = 1)) := by
      funext i
      simp only [readTable,ask,Equiv.symm_apply_apply,row]
    unfold merge
    rw [eq,eq]
    rfl
  have cnt : eventCount _ (fun t => bad (e t)) = eventCount _ bad := by
    rw [eventCount_card,eventCount_card,Nat.card_congr (e.subtypeEquivOfSubtype (p := bad))]
  rw [same,cnt,Fintype.card_congr e]
  exact RandomQuery.prefix_bound (cap w.length)
    (fun s => finish w.length (row s false) (row s true) ≠ characteristic L w) 3 (err w hw)

end NPOracle.ProjectionBucket
