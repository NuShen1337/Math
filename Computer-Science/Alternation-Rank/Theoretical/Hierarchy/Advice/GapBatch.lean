import Theoretical.Hierarchy.Advice.GapMajority
import Theoretical.Rank.RankBatchCompile
import Theoretical.Machines.SAT.RawSATBatchAmplifyModel
import Theoretical.Hierarchy.Toda.TodaBatchModel

namespace NPOracle.GapMajority

open BitEmit AdaptiveSATBlocks BitOracleTime TodaExistential.Timed Polynomial RawSATBatch

private def verdict {n : Nat} (v : Fin n → Option Bool) :=
  decide (votes id false v < votes id true v)

private theorem verdict_clock {X : Type} {s : X → List Bool} {m : X → Nat}
    (hm : Counts s m) (v : ∀ x, Fin (m x) → Option Bool)
    (test : ∀ b : Bool, Checks (rowInput s m) (fun z => v z.1 z.2 = some b)) :
    Tests s (fun x => verdict (v x)) := by
  have count (b : Bool) : Counts s (fun x => votes id b (v x)) := by
    have bit : Tests (rowInput s m) (fun z => decide (v z.1 z.2 = some b)) :=
      (Tests.same (test b) fun z => by simp)
    exact (hm.filter (fun x i => decide (v x i = some b)) bit).same fun x => by simp [votes]
  exact (count false).lt (count true)

/-- Repeat all trials in one nonadaptive batch. Only a strict majority for
true returns true; the error bound allows either convention on ties. -/
theorem batch {O L : List Bool → Prop} (np : InNP O) (c k slots : Polynomial Nat)
    (ask : (w : List Bool) → Transcript (c.eval w.length) → Fin (slots.eval w.length) → List Bool)
    (finish : (w : List Bool) → Transcript (c.eval w.length) → Transcript (slots.eval w.length) → Option Bool)
    (before : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
      (t : ∀ x, Transcript (c.eval (w x).length)) (i : ∀ x, Fin (slots.eval (w x).length)),
      Writes s w → Writes s (fun x => List.ofFn (t x)) → Counts s (fun x => (i x).val) →
      Writes s (fun x => ask (w x) (t x) (i x)))
    (after : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
      (t : ∀ x, Transcript (c.eval (w x).length)) (ans : ∀ x, Transcript (slots.eval (w x).length))
      (b : Bool), Writes s w → Writes s (fun x => List.ofFn (t x)) →
      Writes s (fun x => List.ofFn (ans x)) →
      Checks s (fun x => finish (w x) (t x) (ans x) = some b))
    (pos : ∀ n, 0 < k.eval n)
    (gap : ∀ w : List Bool,
      let out := fun t => finish w t (fun i => characteristic O (ask w t i))
      Fintype.card (Transcript (c.eval w.length)) +
        k.eval w.length * eventCount _ (fun t => out t = some (!(characteristic L w))) ≤
        k.eval w.length * eventCount _ (fun t => out t = some (characteristic L w))) :
    InBPPNPBatch L := by
  let r := fun n => 3 * (k.eval n)^2
  let R : Polynomial Nat := C 3 * k^2
  have hr (n : Nat) : r n = R.eval n := by simp [r,R]
  let queries := fun (w : List Bool) (t : Transcript (r w.length * c.eval w.length))
      (i : Fin (r w.length * slots.eval w.length)) =>
    let z := finProdFinEquiv.symm i
    ask w (readTable t z.1) z.2
  let result := fun (w : List Bool) (t : Transcript (r w.length * c.eval w.length))
      (a : Transcript (r w.length * slots.eval w.length)) =>
    verdict (fun i => finish w (readTable t i) (readTable a i))
  have install : ∃ A, RankTruncation.Implements A (fun n => r n * c.eval n)
      (fun n => r n * slots.eval n) queries result := by
    refine RankTruncation.assemble ⟨R*c,by funext n; simp only [hr,eval_mul]⟩
      ⟨R*slots,by funext n; simp only [hr,eval_mul]⟩ _ _ ?_ ?_
    · intro X s w t i hw ht hi
      have hs := hw.length.eval slots
      have row := Writes.subrow (bits := t) (hw.length.eval c) ht
        (fun x => (finProdFinEquiv.symm (i x)).1) (Counts.prodLeft (i := i) hi hs)
      exact before w (fun x => readTable (t x) (finProdFinEquiv.symm (i x)).1)
        (fun x => (finProdFinEquiv.symm (i x)).2) hw row (Counts.prodRight (i := i) hi hs)
    · intro X s w t ans hw ht ha
      let m := fun x => r (w x).length
      have hm : Counts s m := (hw.length.eval R).same fun x => (hr _).symm
      have input := Writes.subrow (bits := fun z : Rows m => t z.1)
        ((hw.length.eval c).row m) (ht.row m) (fun z => z.2) (Counts.column s m)
      have reply := Writes.subrow (bits := fun z : Rows m => ans z.1)
        ((hw.length.eval slots).row m) (ha.row m) (fun z => z.2) (Counts.column s m)
      exact verdict_clock hm (fun x i => finish (w x) (readTable (t x) i) (readTable (ans x) i))
        (fun b => after (fun z : Rows m => w z.1) (fun z => readTable (t z.1) z.2)
          (fun z => readTable (ans z.1) z.2) b (hw.row m) input reply)
  obtain ⟨A,_,spec⟩ := install
  refine ⟨O,np,A,fun w => ?_⟩
  obtain ⟨e,run⟩ := spec w
  let f := e.trans (splitTapes (copies := r w.length) (coins := c.eval w.length))
  let out := fun t => finish w t (fun i => characteristic O (ask w t i))
  let truth := characteristic L w
  let bad := fun x : Fin (r w.length) → Transcript (c.eval w.length) =>
    votes out truth x ≤ votes out (!truth) x
  have eq : eventCount _ (fun t => bad (f t)) = eventCount _ bad := by
    rw [eventCount_card,eventCount_card,Nat.card_congr (f.subtypeEquivOfSubtype (p := bad))]
  rw [Fintype.card_congr f]
  have h := amplify out truth (k.eval w.length) (pos _) (gap w)
  refine le_trans (b := 3 * eventCount _ (fun t => bad (f t)))
    (Nat.mul_le_mul_left _ (eventCount_mono ?_)) (eq.symm ▸ h)
  intro t wrong
  rw [(run t).2] at wrong
  have same : result w (e t) (fun i => characteristic O (queries w (e t) i)) =
      verdict (fun i => out (f t i)) := by
    apply congrArg verdict
    funext i
    apply congrArg (finish w (readTable (e t) i))
    funext j
    simp only [queries,readTable,Equiv.symm_apply_apply]
    rfl
  rw [same] at wrong
  change verdict _ ≠ truth at wrong
  unfold bad
  cases ht : truth <;> rw [ht] at wrong <;> simp [verdict,votes] at wrong ⊢ <;> omega

end NPOracle.GapMajority

