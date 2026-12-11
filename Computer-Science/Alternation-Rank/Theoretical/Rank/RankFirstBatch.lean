import Theoretical.Rank.RankBatchTail
import Theoretical.Rank.RankFirstClock

namespace NPOracle.RankTruncation

open BitEmit AdaptiveSATBlocks BatchAdvice BitOracleTime TodaExistential.Timed Polynomial RawSATBatch

namespace Attempts

def split (k c : Nat) : Transcript (k*c+1) ≃ (Fin k → Transcript c) × Bool :=
  (splitCoin (k*c)).trans (Equiv.prodCongr
    { toFun := readTable
      invFun := fun rows i => rows (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      left_inv := by intro t; funext i; exact congrArg t (finProdFinEquiv.apply_symm_apply i)
      right_inv := by intro t; funext i j; simp [readTable] }
    (Equiv.refl _))

variable {c : Nat → Nat} (D : Family c) (k p : Nat → Nat)

def ask (c : Nat → Nat) (w : List Bool) (t : Transcript (k w.length * c w.length + 1))
    (i : Fin (k w.length * (p w.length + 1))) :=
  let z := finProdFinEquiv.symm i
  query (c := c) w (readTable (sampleTape t) z.1) z.2.val

def hit {m n : Nat} (ans : Transcript (m*(n+1))) : Transcript m :=
  fun i => !(readTable ans i (Fin.last n))

def finish (w : List Bool) (t : Transcript (k w.length * c w.length + 1))
    (ans : Transcript (k w.length * (p w.length + 1))) :=
  firstHit (hit ans) (fun i =>
    result (D w (readTable (sampleTape t) i)).bottom (readTable ans i) (t (Fin.last _)))
    (t (Fin.last _))

theorem installMany (C K P : Polynomial Nat) (M : Family C.eval) (clock : Clocked M) :
    ∃ A, Implements A (fun n => K.eval n * C.eval n + 1) (fun n => K.eval n * (P.eval n + 1))
      (ask K.eval P.eval C.eval) (finish M K.eval P.eval) := by
  refine assemble ⟨K*C+1,by funext n; simp⟩ ⟨K*(P+1),by funext n; simp⟩ _ _ ?_ ?_
  · intro X s w t i hw ht hi
    have hc := hw.length.eval C
    have hk := hw.length.eval K
    have hp := (hw.length.eval P).add (Counts.constant _ 1)
    have tape := sample_writer (hk.mul hc) t ht
    have left := Counts.prodLeft (i := i) hi hp
    have right := Counts.prodRight (i := i) hi hp
    have row := Writes.subrow (bits := fun x => sampleTape (t x)) hc tape
      (fun x => (finProdFinEquiv.symm (i x)).1) left
    exact right.unary.append (hw.pair row)
  · intro X s w t ans hw ht ha
    let m := fun x => K.eval (w x).length
    have hc := hw.length.eval C
    have hk : Counts s m := hw.length.eval K
    have hp := hw.length.eval P
    have tape := sample_writer (hk.mul hc) t ht
    have fair := Tests.digit (f := t) ht (fun x => Fin.last _) (hk.mul hc)
    have input := Writes.subrow (bits := fun z : Rows m => sampleTape (t z.1))
      (hc.row m) (tape.row m) (fun z => z.2) (Counts.column s m)
    have reply := Writes.subrow (bits := fun z : Rows m => ans z.1)
      ((hp.row m).add (Counts.constant _ 1)) (ha.row m) (fun z => z.2) (Counts.column s m)
    have base := Uniform.bottom clock (fun z : Rows m =>
      ⟨w z.1,readTable (sampleTape (t z.1)) z.2⟩) ((hw.row m).pair input)
    have sent := Tests.digit (f := fun z : Rows m => readTable (ans z.1) z.2)
      reply (fun z => Fin.last _) (hp.row m)
    have value := result_writer base (fair.row m) (hp.row m)
      (fun z => readTable (ans z.1) z.2) reply
    exact firstHit_writer hk (fun x => hit (ans x)) (fun x i =>
      result (M (w x) (readTable (sampleTape (t x)) i)).bottom
        (readTable (ans x) i) (t x (Fin.last _)))
      (Writes.digits hk _ sent.not) (Writes.digits hk _ value) fair

end Attempts

theorem first_batch (c k p : Polynomial Nat) (D : Family c.eval) (L : List Bool → Prop)
    (clock : Clocked D) (valid : Valid D)
    (ok : ∀ w t, ¬overflow D p.eval w t → actual D w t = characteristic L w)
    (enough : ∀ w : List Bool, Fintype.card (Transcript (c.eval w.length)) ≤
      k.eval w.length * eventCount _ (fun t => ¬overflow D p.eval w t)) :
    InBPPNPBatch L := by
  obtain ⟨A,_,spec⟩ := Attempts.installMany c k p D clock
  obtain ⟨O,np,oracle⟩ := Uniform.batch clock (p := fun a => p.eval a.1.length)
    (fun a => valid a.1 a.2)
  refine ⟨O,np,A,?_⟩
  intro w
  obtain ⟨e,he⟩ := spec w
  let f := e.trans (Attempts.split (k.eval w.length) (c.eval w.length))
  let out := actual D w
  let miss := overflow D p.eval w
  let bad := fun z : (Fin (k.eval w.length) → Transcript (c.eval w.length)) × Bool =>
    first out miss (List.ofFn z.1) z.2 ≠ characteristic L w
  have same : (fun t => A.output (characteristic O) w t ≠ characteristic L w) =
      fun t => bad (f t) := by
    funext t
    rw [(he t).2]
    let ts := (f t).1
    let ans := fun i => characteristic O (Attempts.ask k.eval p.eval c.eval w (e t) i)
    have correct (i : Fin (k.eval w.length)) (j : Fin (p.eval w.length+1)) :
        readTable ans i j = true ↔ (D w (ts i)).reaches (j.val+1) := by
      classical
      simp only [ans,readTable,Attempts.ask,Equiv.symm_apply_apply,characteristic,decide_eq_true_eq]
      exact oracle ⟨w,ts i⟩ j
    have hh (i) : Attempts.hit ans i = true ↔ ¬miss (ts i) := by
      simp only [Attempts.hit,Bool.not_eq_true',← Bool.not_eq_true]
      exact not_congr (correct i (Fin.last _))
    unfold bad Attempts.finish
    apply congrArg (fun b => b ≠ characteristic L w)
    apply firstHit_eq out miss ts _ _ _ hh
    intro i hi
    let d := D w (ts i)
    obtain ⟨r,hr⟩ := rank_exists d.graph d.output d.system (valid w (ts i))
    obtain ⟨lastBit,h⟩ := readout (valid w (ts i)) hr (readTable ans i)
      (correct i) (e t (Fin.last _))
    have low : ¬p.eval w.length < r := fun lt =>
      (hh i).mp hi ((correct i (Fin.last _)).mp (lastBit.mpr lt))
    rw [ite_eq_right low] at h
    exact h
  have cnt : eventCount _ (fun t => bad (f t)) = eventCount _ bad := by
    rw [eventCount_card,eventCount_card,Nat.card_congr (f.subtypeEquivOfSubtype (p := bad))]
  rw [same,cnt,Fintype.card_congr f]
  have pos : 0 < k.eval w.length := by
    have h := enough w
    have hp : 0 < Fintype.card (Transcript (c.eval w.length)) := Fintype.card_pos
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,zero_mul] at h
    omega
  exact (Nat.mul_le_mul_right _ (show 3 ≤ 4 by decide)).trans
    (first_quarter out miss _ (ok w) _ pos (enough w))

end NPOracle.RankTruncation
