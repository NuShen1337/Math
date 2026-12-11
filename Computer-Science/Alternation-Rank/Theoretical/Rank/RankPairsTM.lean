import Theoretical.Rank.RankPairsTMModel
import Theoretical.Rank.RankPairTM
import Theoretical.Rank.RankRowsTM

namespace NPOracle.RankPairsTM

open Turing StateTransition
open RankRowsTM (encodeWords length_words encodeWords_ofFn reencode_rows)

private abbrev RunsIn (a b : Cfg) (bound : Nat) : Prop :=
  Nonempty (EvalsToInTime machine.step a (some b) bound)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (k : RunsIn b c q) :
    RunsIn a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step p q a b (some c) h k⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : RunsIn a b p) (hp : p ≤ q) : RunsIn a b q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private def pairImage (ok : Bool) (s : Stacks) (c : RankPairTM.Cfg) : Cfg :=
  config (some (c.l.elim .afterPair Label.pair)) { status ok with pair := c.var } s c.stk

private theorem pair_update (s : Stacks) (p : ∀ k, List (RankPairTM.Alphabet k)) (k : RankPairTM.Stack)
    (w : List (RankPairTM.Alphabet k)) :
    Function.update (stores s p) (.pair k) w = stores s (Function.update p k w) := by
  funext j
  cases j with
  | pair j =>
    by_cases h : j = k
    · subst j; simp [stores]
    · have ne : Stack.pair j ≠ .pair k := fun h' => h (Stack.pair.inj h')
      simp [stores, Function.update_of_ne ne, Function.update_of_ne h]
  | witness | anchorsSeen | laterSeen | width | reversed | anchor | signs | copyScratch =>
    simp [stores, Function.update]

private theorem pair_aux (ok : Bool) (s : Stacks) (q : RankPairTM.Code)
    (r : RankPairTM.Register) (p : ∀ k, List (RankPairTM.Alphabet k)) :
    TM2.stepAux (liftPair q) { status ok with pair := r } (stores s p) =
      pairImage ok s (TM2.stepAux q r p) := by
  induction q generalizing r p with
  | push k f q ih =>
    simp only [liftPair, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftPair q) _) (pair_update s p k (f r :: p k))).trans (ih _ _)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftPair, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftPair q) _) (pair_update s p k (p k).tail)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f p q hp hq => cases hf : f r <;> simp [liftPair, TM2.stepAux, hf, hp, hq] <;> rfl
  | goto f => rfl
  | halt => rfl

private theorem pair_step_lift (ok : Bool) (s : Stacks) {a b : RankPairTM.Cfg}
    (h : RankPairTM.machine.step a = some b) :
    machine.step (pairImage ok s a) = some (pairImage ok s b) := by
  cases a with
  | mk l r p =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (RankPairTM.instructions l) r p) = some b at h
      cases h
      exact congrArg some (pair_aux ok s (RankPairTM.instructions l) r p)

private def appendSeen (right : Bool) (bits : List Bool) (s : Stacks) : Stacks :=
  if right then { s with laterSeen := bits ++ s.laterSeen }
  else { s with anchorsSeen := bits ++ s.anchorsSeen }

private def savedSource (src : CopySource) (s : Stacks) : List Bool :=
  match src with
  | .anchor => s.anchor
  | .signs => s.signs

private def putSource (src : CopySource) (s : Stacks) (bits : List Bool) : Stacks :=
  match src with
  | .anchor => { s with anchor := bits }
  | .signs => { s with signs := bits }

private def appendTarget (src : CopySource) (bits : List Bool) (p : RankPairTM.Stacks) : RankPairTM.Stacks :=
  match src with
  | .anchor => { p with left := bits ++ p.left }
  | .signs => { p with signs := bits ++ p.signs }

private def resetStack (which : Cleanup) (p : RankPairTM.Stacks)
    (xs : List (RankPairTM.Alphabet (cleanStack which))) : RankPairTM.Stacks :=
  match which with
  | .deltas => { p with past := xs }
  | .positive => { p with positiveMarks := xs }
  | .negative => { p with negativeMarks := xs }

local macro "pairs_step" : tactic =>
  `(tactic| simp [machine, config, stores, ready, pairImage, status, instructions, jump, reject,
    transfer, journal, journalAlphabet, source, sourceAlphabet, target, targetAlphabet, afterCopy, cleanStack,
    afterClean, appendSeen, savedSource, putSource, appendTarget, resetStack, RankPairTM.config, RankPairTM.stores,
    RankPairTM.clear, RankPairTM.final, Option.elim, FinTM2.step, TM2.step, TM2.stepAux,
    Function.update] <;> congr <;> funext k <;> cases k with
    | pair j => cases j <;> rfl
    | witness | anchorsSeen | laterSeen | width | reversed | anchor | signs | copyScratch => rfl)

private theorem outer_word (s : Stacks) (ok b : Bool) :
    machine.step (ready .outer ok { s with width := () :: s.width, witness := b :: s.witness }) =
      some (ready (.readWord false) ok { s with width := () :: s.width, witness := b :: s.witness }) := by pairs_step

private theorem outer_done (s : Stacks) (ok : Bool) :
    machine.step (ready .outer ok { s with witness := [] }) =
      some (ready .restoreWitness ok { s with witness := [] }) := by pairs_step

private theorem inner_word (s : Stacks) (ok b : Bool) :
    machine.step (ready .inner ok { s with witness := b :: s.witness }) =
      some (ready (.readWord true) ok { s with witness := b :: s.witness }) := by pairs_step

private theorem inner_done (s : Stacks) (ok : Bool) :
    machine.step (ready .inner ok { s with witness := [] }) =
      some (ready .restoreLater ok { s with witness := [] }) := by pairs_step

private theorem read_bit (s : Stacks) (ok right b : Bool) :
    machine.step (ready (.readWord right) ok { s with width := () :: s.width, witness := b :: s.witness }) =
      some (ready (.readWord right) ok (appendSeen right [b] { s with reversed := b :: s.reversed })) := by
  cases right <;> pairs_step

private theorem read_end (s : Stacks) (ok right : Bool) :
    machine.step (ready (.readWord right) ok { s with width := [] }) =
      some (ready (.prepareWord right) ok { s with width := [] }) := by pairs_step

private theorem prepare_anchor_bit (s : Stacks) (ok b : Bool) :
    machine.step (ready (.prepareWord false) ok { s with reversed := b :: s.reversed }) =
      some (ready (.prepareWord false) ok { s with width := () :: s.width, anchor := b :: s.anchor }) := by pairs_step

private theorem prepare_anchor_end (s : Stacks) (ok : Bool) :
    machine.step (ready (.prepareWord false) ok { s with reversed := [] }) =
      some (ready .inner ok { s with reversed := [] }) := by pairs_step

private theorem prepare_right_bit (s : Stacks) (ok b : Bool) (p : RankPairTM.Stacks) :
    machine.step (ready (.prepareWord true) ok { s with reversed := b :: s.reversed } p) =
      some (ready (.prepareWord true) ok { s with width := () :: s.width } { p with right := b :: p.right }) := by
  pairs_step

private theorem prepare_right_end (s : Stacks) (ok : Bool) (p : RankPairTM.Stacks) :
    machine.step (ready (.prepareWord true) ok { s with reversed := [] } p) =
      some (ready (.copy .anchor) ok { s with reversed := [] } p) := by pairs_step

private theorem copy_bit (src : CopySource) (s : Stacks) (ok b : Bool) (p : RankPairTM.Stacks) :
    machine.step (ready (.copy src) ok (putSource src s (b :: savedSource src s)) p) =
      some (ready (.copy src) ok { s with copyScratch := b :: s.copyScratch } p) := by cases src <;> pairs_step

private theorem copy_end (src : CopySource) (s : Stacks) (ok : Bool) (p : RankPairTM.Stacks) :
    machine.step (ready (.copy src) ok (putSource src s []) p) =
      some (ready (.restoreCopy src) ok (putSource src s []) p) := by cases src <;> pairs_step

private theorem restore_copy_bit (src : CopySource) (s : Stacks) (ok b : Bool) (p : RankPairTM.Stacks) :
    machine.step (ready (.restoreCopy src) ok { s with copyScratch := b :: s.copyScratch } p) =
      some (ready (.restoreCopy src) ok (putSource src s (b :: savedSource src s)) (appendTarget src [b] p)) := by
  cases src <;> pairs_step

private theorem restore_copy_end (src : CopySource) (s : Stacks) (ok : Bool) (p : RankPairTM.Stacks) :
    machine.step (ready (.restoreCopy src) ok { s with copyScratch := [] } p) =
      some (ready (afterCopy src) ok { s with copyScratch := [] } p) := by cases src <;> pairs_step

private theorem result_step (s : Stacks) (ok result : Bool) (ds : List RankPairTM.Delta) (ps qs : List Bool) :
    machine.step (pairImage ok s (RankPairTM.final [] ds ps qs result)) =
      some (ready (.clean .deltas) (ok && result) s { past := ds, positiveMarks := ps, negativeMarks := qs }) := by
  pairs_step

private theorem cleanup_bit (which : Cleanup) (s : Stacks) (ok : Bool) (p : RankPairTM.Stacks)
    (b : RankPairTM.Alphabet (cleanStack which)) (bs : List (RankPairTM.Alphabet (cleanStack which))) :
    machine.step (ready (.clean which) ok s (resetStack which p (b :: bs))) =
      some (ready (.clean which) ok s (resetStack which p bs)) := by cases which <;> pairs_step

private theorem cleanup_end (which : Cleanup) (s : Stacks) (ok : Bool) (p : RankPairTM.Stacks) :
    machine.step (ready (.clean which) ok s (resetStack which p [])) =
      some (ready (afterClean which) ok s (resetStack which p [])) := by cases which <;> pairs_step

private theorem restore_later_bit (s : Stacks) (ok b : Bool) :
    machine.step (ready .restoreLater ok { s with laterSeen := b :: s.laterSeen }) =
      some (ready .restoreLater ok { s with witness := b :: s.witness }) := by pairs_step

private theorem restore_later_end (s : Stacks) (ok : Bool) :
    machine.step (ready .restoreLater ok { s with laterSeen := [] }) =
      some (ready .clearAnchor ok { s with laterSeen := [] }) := by pairs_step

private theorem clear_anchor_bit (s : Stacks) (ok b : Bool) :
    machine.step (ready .clearAnchor ok { s with anchor := b :: s.anchor }) =
      some (ready .clearAnchor ok s) := by pairs_step

private theorem clear_anchor_end (s : Stacks) (ok : Bool) :
    machine.step (ready .clearAnchor ok { s with anchor := [] }) = some (ready .outer ok { s with anchor := [] }) := by
  pairs_step

private theorem restore_witness_bit (s : Stacks) (ok b : Bool) :
    machine.step (ready .restoreWitness ok { s with anchorsSeen := b :: s.anchorsSeen }) =
      some (ready .restoreWitness ok { s with witness := b :: s.witness }) := by pairs_step

private theorem restore_witness_end (s : Stacks) (ok : Bool) :
    machine.step (ready .restoreWitness ok { s with anchorsSeen := [] }) =
      some (config none (status ok) { s with anchorsSeen := [] } (fun _ => [])) := by pairs_step

private theorem read_run (s : Stacks) (ok right : Bool) (bits : List Bool) :
    RunsIn (ready (.readWord right) ok
      { s with witness := bits ++ s.witness, width := List.replicate bits.length () })
      (ready (.prepareWord right) ok
        (appendSeen right bits.reverse { s with width := [], reversed := bits.reverse ++ s.reversed }))
      (bits.length + 1) := by
  induction bits generalizing s with
  | nil =>
    have run := one (read_end s ok right)
    cases right <;> simpa [appendSeen] using run
  | cons b bits ih =>
    have first := one (read_bit { s with witness := bits ++ s.witness, width := List.replicate bits.length () }
      ok right b)
    have rest := ih (appendSeen right [b] { s with reversed := b :: s.reversed })
    cases right <;> simpa [appendSeen, List.replicate_succ, List.reverse_cons, List.append_assoc, Nat.add_left_comm]
      using thenRun first rest

private theorem prepare_anchor_run (s : Stacks) (ok : Bool) (bits : List Bool) :
    RunsIn (ready (.prepareWord false) ok { s with reversed := bits })
      (ready .inner ok
        { s with reversed := [], width := List.replicate bits.length () ++ s.width, anchor := bits.reverse ++ s.anchor })
      (bits.length + 1) := by
  induction bits generalizing s with
  | nil => simpa using one (prepare_anchor_end s ok)
  | cons b bits ih =>
    have first := one (prepare_anchor_bit { s with reversed := bits } ok b)
    have rest := ih { s with width := () :: s.width, anchor := b :: s.anchor }
    have h : List.replicate bits.length () ++ () :: s.width =
        List.replicate (bits.length + 1) () ++ s.width := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have run := thenRun first rest
    dsimp only at run
    rw [h] at run
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using run

private theorem prepare_right_run (s : Stacks) (ok : Bool) (bits : List Bool) (p : RankPairTM.Stacks) :
    RunsIn (ready (.prepareWord true) ok { s with reversed := bits } p)
      (ready (.copy .anchor) ok
        { s with reversed := [], width := List.replicate bits.length () ++ s.width }
        { p with right := bits.reverse ++ p.right })
      (bits.length + 1) := by
  induction bits generalizing s p with
  | nil => simpa using one (prepare_right_end s ok p)
  | cons b bits ih =>
    have first := one (prepare_right_bit { s with reversed := bits } ok b p)
    have rest := ih { s with width := () :: s.width } { p with right := b :: p.right }
    have h : List.replicate bits.length () ++ () :: s.width =
        List.replicate (bits.length + 1) () ++ s.width := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have run := thenRun first rest
    dsimp only at run
    rw [h] at run
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using run

private theorem copy_run (src : CopySource) (s : Stacks) (ok : Bool) (p : RankPairTM.Stacks) (bits : List Bool) :
    RunsIn (ready (.copy src) ok (putSource src s bits) p)
      (ready (.restoreCopy src) ok (putSource src { s with copyScratch := bits.reverse ++ s.copyScratch } []) p)
      (bits.length + 1) := by
  induction bits generalizing s with
  | nil => simpa using one (copy_end src s ok p)
  | cons b bits ih =>
    have first := one (copy_bit src (putSource src s bits) ok b p)
    have rest := ih { s with copyScratch := b :: s.copyScratch }
    cases src <;> simpa [putSource, savedSource, List.reverse_cons, List.append_assoc, Nat.add_left_comm]
      using thenRun first rest

private theorem restore_copy_run (src : CopySource) (s : Stacks) (ok : Bool) (p : RankPairTM.Stacks)
    (bits : List Bool) :
    RunsIn (ready (.restoreCopy src) ok { s with copyScratch := bits } p)
      (ready (afterCopy src) ok (putSource src { s with copyScratch := [] } (bits.reverse ++ savedSource src s))
        (appendTarget src bits.reverse p)) (bits.length + 1) := by
  induction bits generalizing s p with
  | nil =>
    have run := one (restore_copy_end src s ok p)
    cases src <;> simpa [putSource, savedSource, appendTarget] using run
  | cons b bits ih =>
    have first := one (restore_copy_bit src { s with copyScratch := bits } ok b p)
    have rest := ih (putSource src s (b :: savedSource src s)) (appendTarget src [b] p)
    cases src <;> simpa [putSource, savedSource, appendTarget, List.reverse_cons, List.append_assoc, Nat.add_left_comm]
      using thenRun first rest

private theorem copy_stage (src : CopySource) (s : Stacks) (ok : Bool) (p : RankPairTM.Stacks) :
    RunsIn (ready (.copy src) ok { s with copyScratch := [] } p)
      (ready (afterCopy src) ok { s with copyScratch := [] }
        (appendTarget src (savedSource src s) p))
      (2 * (savedSource src s).length + 2) := by
  let bits := savedSource src s
  have first := copy_run src { s with copyScratch := [] } ok p bits
  have rest := restore_copy_run src (putSource src s []) ok p bits.reverse
  have clock : bits.length + 1 + (bits.reverse.length + 1) = 2 * bits.length + 2 := by
    simp only [List.length_reverse]
    omega
  cases src <;> simp only [putSource, List.append_nil] at first rest
  all_goals
    have run := thenRun first rest
    rw [clock] at run
    simpa [bits, putSource, savedSource, appendTarget] using run

private theorem cleanup_run (which : Cleanup) (s : Stacks) (ok : Bool) (p : RankPairTM.Stacks)
    (xs : List (RankPairTM.Alphabet (cleanStack which))) :
    RunsIn (ready (.clean which) ok s (resetStack which p xs))
      (ready (afterClean which) ok s (resetStack which p [])) (xs.length + 1) := by
  induction xs with
  | nil => exact one (cleanup_end which s ok p)
  | cons b xs ih =>
    simpa only [List.length_cons, show 1 + (xs.length + 1) = xs.length + 1 + 1 by omega] using
      thenRun (one (cleanup_bit which s ok p b xs)) ih

private theorem restore_later_run (s : Stacks) (ok : Bool) (bits : List Bool) :
    RunsIn (ready .restoreLater ok { s with laterSeen := bits })
      (ready .clearAnchor ok { s with laterSeen := [], witness := bits.reverse ++ s.witness })
      (bits.length + 1) := by
  induction bits generalizing s with
  | nil => simpa using one (restore_later_end s ok)
  | cons b bits ih =>
    have first := one (restore_later_bit { s with laterSeen := bits } ok b)
    have rest := ih { s with witness := b :: s.witness }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun first rest

private theorem clear_anchor_run (s : Stacks) (ok : Bool) (bits : List Bool) :
    RunsIn (ready .clearAnchor ok { s with anchor := bits }) (ready .outer ok { s with anchor := [] })
      (bits.length + 1) := by
  induction bits with
  | nil => exact one (clear_anchor_end s ok)
  | cons b bits ih =>
    simpa [Nat.add_left_comm] using thenRun (one (clear_anchor_bit { s with anchor := bits } ok b)) ih

private theorem restore_witness_run (s : Stacks) (ok : Bool) (bits : List Bool) :
    RunsIn (ready .restoreWitness ok { s with anchorsSeen := bits })
      (config none (status ok) { s with anchorsSeen := [], witness := bits.reverse ++ s.witness } (fun _ => []))
      (bits.length + 1) := by
  induction bits generalizing s with
  | nil => simpa using one (restore_witness_end s ok)
  | cons b bits ih =>
    have first := one (restore_witness_bit { s with anchorsSeen := bits } ok b)
    have rest := ih { s with witness := b :: s.witness }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun first rest

private def pairVerdict {n : Nat} (signs : List Bool) (x y : Transcript n) : Bool :=
  CertificateVerifier.pairTest (ThresholdEncoding.readSigns n signs) x y

private theorem run_one_pair {n : Nat} (x y : Transcript n) (s : Stacks) (ok : Bool)
    (hn : 0 < n) (hs : s.signs.length = 2 * (n * n)) :
    RunsIn (ready .inner ok
      { s with
        witness := List.ofFn y ++ s.witness
        width := List.replicate n ()
        anchor := List.ofFn x
        reversed := []
        copyScratch := [] })
      (ready .inner (ok && pairVerdict s.signs x y)
        { s with
          width := List.replicate n ()
          anchor := List.ofFn x
          reversed := []
          copyScratch := []
          laterSeen := (List.ofFn y).reverse ++ s.laterSeen })
      (pairCost n) := by
  let dx := List.ofFn x
  let dy := List.ofFn y
  let result := pairVerdict s.signs x y
  let frame : Stacks := { s with width := List.replicate n (), anchor := dx, reversed := [], copyScratch := [] }
  let loaded : Stacks := { frame with laterSeen := dy.reverse ++ s.laterSeen }
  have hlen : dy.length = n := List.length_ofFn
  have dyne : dy ≠ [] := by intro e; rw [e, List.length_nil] at hlen; omega
  obtain ⟨b, wordTail, e⟩ := List.exists_cons_of_ne_nil dyne
  have enter : RunsIn (ready .inner ok { frame with witness := dy ++ s.witness })
      (ready (.readWord true) ok { frame with witness := dy ++ s.witness }) 1 := by
    simpa only [e, List.cons_append] using one (inner_word { frame with witness := wordTail ++ s.witness } ok b)
  have read := read_run frame ok true dy
  have prepare := prepare_right_run { loaded with width := [] } ok dy.reverse {}
  have loadLeft := copy_stage .anchor loaded ok { right := dy }
  have loadSigns := copy_stage .signs loaded ok { left := dx, right := dy }
  obtain ⟨ps, qs, hp, hq, compare⟩ := RankPairTM.run_pair_resettable s.signs hs x y
  have pairRun := map_timed_run (pairImage ok loaded) (fun _ _ => pair_step_lift ok loaded) compare
  let deltas := List.ofFn fun i => RankPairTM.difference (x i) (y i)
  have verdict := one (result_step loaded ok result deltas ps qs)
  have cleanD := cleanup_run .deltas loaded (ok && result) { positiveMarks := ps, negativeMarks := qs } deltas
  have cleanP := cleanup_run .positive loaded (ok && result) { negativeMarks := qs } ps
  have cleanN := cleanup_run .negative loaded (ok && result) {} qs
  simp only [frame, hlen, List.append_nil, appendSeen, ite_true] at read
  simp only [loaded, frame, hlen, List.reverse_reverse, List.length_reverse, List.append_nil] at prepare
  simp only [savedSource, appendTarget, List.append_nil, frame, loaded, afterCopy] at loadLeft loadSigns
  simp only [loaded, frame] at pairRun verdict cleanD cleanP cleanN
  have run := thenRun (thenRun (thenRun (thenRun (thenRun (thenRun (thenRun (thenRun (thenRun
    enter read) prepare) loadLeft) loadSigns) pairRun) verdict) cleanD) cleanP) cleanN
  have hd : deltas.length = n := List.length_ofFn
  have hx : dx.length = n := List.length_ofFn
  refine widen run ?_
  change 1 + (n + 1) + (n + 1) + (2 * dx.length + 2) + (2 * s.signs.length + 2) +
    RankPairTM.timeBound n + 1 + (deltas.length + 1) + (ps.length + 1) + (qs.length + 1) ≤ pairCost n
  rw [pairCost, hd, hx, hs]
  omega

private theorem run_inner {n : Nat} (x : Transcript n) (xs : List (Transcript n)) (s : Stacks) (ok : Bool)
    (hn : 0 < n) (hs : s.signs.length = 2 * (n * n)) :
    RunsIn (ready .inner ok
      { s with
        witness := encodeWords xs
        width := List.replicate n ()
        anchor := List.ofFn x
        reversed := []
        copyScratch := [] })
      (ready .inner (ok && xs.all (pairVerdict s.signs x))
        { s with
          witness := []
          width := List.replicate n ()
          anchor := List.ofFn x
          reversed := []
          copyScratch := []
          laterSeen := (encodeWords xs).reverse ++ s.laterSeen })
      (xs.length * pairCost n) := by
  induction xs generalizing s ok with
  | nil =>
    simp only [encodeWords, List.flatMap_nil, List.all_nil, Bool.and_true, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_mul]
    exact ⟨EvalsToInTime.refl machine.step _⟩
  | cons y ys ih =>
    have first := run_one_pair x y { s with witness := encodeWords ys } ok hn hs
    have rest := ih { s with laterSeen := (List.ofFn y).reverse ++ s.laterSeen }
      (ok && pairVerdict s.signs x y) hs
    have run := thenRun first rest
    have clock : pairCost n + ys.length * pairCost n = (y :: ys).length * pairCost n := by
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm (pairCost n)]
    rw [clock] at run
    simpa only [encodeWords, List.flatMap_cons, List.all_cons, Bool.and_assoc, List.reverse_append,
      List.append_assoc] using run

private theorem run_anchor {n : Nat} (x : Transcript n) (xs : List (Transcript n)) (s : Stacks) (ok : Bool)
    (hn : 0 < n) (hs : s.signs.length = 2 * (n * n)) :
    RunsIn (ready .outer ok
      { s with
        witness := encodeWords (x :: xs)
        width := List.replicate n ()
        anchor := []
        reversed := []
        copyScratch := []
        laterSeen := [] })
      (ready .outer (ok && xs.all (pairVerdict s.signs x))
        { s with
          witness := encodeWords xs
          width := List.replicate n ()
          anchor := []
          reversed := []
          copyScratch := []
          laterSeen := []
          anchorsSeen := (List.ofFn x).reverse ++ s.anchorsSeen })
      (3 * n + 6 + xs.length * (pairCost n + n)) := by
  let word := List.ofFn x
  let tail := encodeWords xs
  let frame : Stacks :=
    { s with
      witness := tail
      width := List.replicate n ()
      anchor := []
      reversed := []
      copyScratch := []
      laterSeen := [] }
  let afterRead := { frame with anchorsSeen := word.reverse ++ s.anchorsSeen }
  have hw : word.length = n := List.length_ofFn
  have hne : word ≠ [] := by intro e; rw [e, List.length_nil] at hw; omega
  obtain ⟨b, rest, e⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have enter : RunsIn (ready .outer ok { frame with witness := word ++ tail })
      (ready (.readWord false) ok { frame with witness := word ++ tail }) 1 := by
    simpa only [frame, e, hm, List.cons_append, List.replicate_succ] using
      one (outer_word { frame with witness := rest ++ tail, width := List.replicate m () } ok b)
  have read := read_run frame ok false word
  have prepare := prepare_anchor_run { afterRead with width := [] } ok word.reverse
  have inner := run_inner x xs afterRead ok hn hs
  let result := ok && xs.all (pairVerdict s.signs x)
  let finish : Stacks := { afterRead with witness := [], anchor := word, laterSeen := tail.reverse }
  have leave := one (inner_done finish result)
  have restore := restore_later_run finish result tail.reverse
  have clear := clear_anchor_run afterRead result word
  simp only [frame, hw, List.append_nil, appendSeen, Bool.false_eq_true, ite_false] at read
  simp only [afterRead, frame, List.reverse_reverse, List.length_reverse, hw, List.append_nil] at prepare
  simp only [afterRead, frame, word, List.append_nil] at inner
  simp only [finish, List.reverse_reverse, List.length_reverse, List.append_nil] at restore
  have run := thenRun (thenRun (thenRun (thenRun (thenRun (thenRun enter read) prepare) inner) leave) restore) clear
  have clock :
      1 + (n + 1) + (n + 1) + xs.length * pairCost n + 1 + (tail.length + 1) + (word.length + 1) =
        3 * n + 6 + xs.length * (pairCost n + n) := by
    rw [hw, Nat.mul_add xs.length, show tail.length = xs.length * n from length_words xs]
    omega
  rw [clock] at run
  simpa only [encodeWords, List.flatMap_cons, frame, afterRead, word, tail, result] using run

private def pairsPass {n : Nat} (signs : List Bool) : List (Transcript n) → Bool
  | [] => true
  | x :: xs => xs.all (pairVerdict signs x) && pairsPass signs xs

private theorem run_anchors {n : Nat} (signs seen : List Bool) (words : List (Transcript n)) (ok : Bool)
    (limit : Nat) (hn : 0 < n) (hs : signs.length = 2 * (n * n)) (hl : words.length ≤ limit) :
    RunsIn (ready .outer ok
      { witness := encodeWords words, width := List.replicate n (), signs := signs, anchorsSeen := seen })
      (ready .outer (ok && pairsPass signs words)
        { width := List.replicate n (), signs := signs, anchorsSeen := (encodeWords words).reverse ++ seen })
      (words.length * (3 * n + 6 + limit * (pairCost n + n))) := by
  let B := 3 * n + 6 + limit * (pairCost n + n)
  induction words generalizing seen ok with
  | nil =>
    simp only [encodeWords, List.flatMap_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul,
      pairsPass, Bool.and_true]
    exact ⟨EvalsToInTime.refl machine.step _⟩
  | cons x xs ih =>
    have first := run_anchor x xs { signs := signs, anchorsSeen := seen } ok hn hs
    have tail := ih ((List.ofFn x).reverse ++ seen) (ok && xs.all (pairVerdict signs x)) (by simp at hl; omega)
    have bound : 3 * n + 6 + xs.length * (pairCost n + n) ≤ B := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simp at hl; omega)) _
    have run := thenRun (widen first bound) tail
    have clock : B + xs.length * B = (x :: xs).length * B := by
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm B]
    change RunsIn _ _ (B + xs.length * B) at run
    rw [clock] at run
    simpa only [pairsPass, encodeWords, List.flatMap_cons, List.reverse_append, List.append_assoc, Bool.and_assoc]
      using run

private theorem run_packed {n : Nat} (words : List (Transcript n)) (signs : List Bool)
    (hn : 0 < n) (hs : signs.length = 2 * (n * n)) :
    RunsIn (start n signs (encodeWords words))
      (final n signs (encodeWords words) (pairsPass signs words)) (timeBound n words.length) := by
  let bits := encodeWords words
  let ok := pairsPass signs words
  let frame : Stacks := { width := List.replicate n (), signs := signs }
  have scan := run_anchors signs [] words true words.length hn hs le_rfl
  simp only [List.append_nil, Bool.true_and] at scan
  have finish := one (outer_done { frame with anchorsSeen := bits.reverse } ok)
  have copy := restore_witness_run frame ok bits.reverse
  have run := thenRun (thenRun scan finish) copy
  have clock : words.length * (3 * n + 6 + words.length * (pairCost n + n)) + 1 + (bits.reverse.length + 1) =
      timeBound n words.length := by
    rw [List.length_reverse, show bits.length = words.length * n from length_words words, timeBound,
      show 4 * n + 6 + words.length * (pairCost n + n) = (3 * n + 6 + words.length * (pairCost n + n)) + n by omega,
      Nat.mul_add words.length (3 * n + 6 + words.length * (pairCost n + n))]
    omega
  simpa only [clock, start, final, frame, bits, ok, List.reverse_reverse, List.append_nil] using run

private theorem chronological_ofFn {n rows : Nat} (signs : List Bool) (v : Fin rows → Transcript n) :
    pairsPass signs (List.ofFn v) = chronologicalTest (ThresholdEncoding.readSigns n signs) v := by
  induction rows with
  | zero => simp [pairsPass, chronologicalTest]
  | succ rows ih =>
    rw [List.ofFn_succ, pairsPass, ih]
    unfold chronologicalTest
    rw [List.ofFn_eq_map]
    simp only [List.finRange_succ (n := rows), List.all_cons, List.all_map, Function.comp_def,
      pairVerdict, CertificateVerifier.implies, Fin.not_lt_zero, Fin.succ_pos, Fin.succ_lt_succ_iff,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or, Bool.true_and]

/-- The pair scan returns the original width, sign, and witness stacks
and clears the intermediate stacks for the next phase. -/
theorem run_raw_pairs_final {n : Nat} (k : Nat) (signs bits : List Bool) (hSigns : signs.length = 2 * (n * n))
    (hk : k < 2 ^ n) (hbits : bits.length = (k + 1) * n) :
    Nonempty (EvalsToInTime machine.step (start n signs bits)
      (some (final n signs bits (chronologicalTest (ThresholdEncoding.readSigns n signs)
        (ThresholdEncoding.readTable (rows := k + 1) bits)))) (timeBound n (k + 1))) := by
  by_cases hq : n = 0
  · subst n
    have hz : k = 0 := by simp at hk; omega
    have hb : bits = [] := List.length_eq_zero_iff.mp (by simpa using hbits)
    subst k
    subst bits
    let frame : Stacks := { signs := signs }
    have run := thenRun (one (outer_done frame true)) (one (restore_witness_end frame true))
    have ok : chronologicalTest (ThresholdEncoding.readSigns 0 signs)
        (ThresholdEncoding.readTable (rows := 1) ([] : List Bool)) = true := by
      simp [chronologicalTest, List.finRange_succ, CertificateVerifier.implies]
    rw [ok]
    exact widen run (by simp [timeBound])
  · let v : Fin (k + 1) → Transcript n := ThresholdEncoding.readTable bits
    let words := List.ofFn v
    have encoded : encodeWords words = bits := (encodeWords_ofFn v).trans (reencode_rows bits hbits)
    have run := run_packed words signs (Nat.pos_of_ne_zero hq) hSigns
    rw [encoded, show words.length = k + 1 from List.length_ofFn] at run
    simpa only [words, chronological_ofFn] using run

/-- Compare every earlier word with every later word in the certificate.
The pair sweep restores the witness and the sign planes, and uses only
the original two-word comparison as its compatibility test. -/
theorem run_raw_pairs {n : Nat} (k : Nat) (signs bits : List Bool) (hSigns : signs.length = 2 * (n * n))
    (hk : k < 2 ^ n) (hbits : bits.length = (k + 1) * n) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start n signs bits) (some c) (timeBound n (k + 1))) ∧
      machine.step c = none ∧
      accepted c = chronologicalTest (ThresholdEncoding.readSigns n signs)
        (ThresholdEncoding.readTable (rows := k + 1) bits) ∧
      witnessTape c = bits ∧ signTape c = signs := by
  exact ⟨_, run_raw_pairs_final k signs bits hSigns hk hbits, rfl, rfl, rfl, rfl⟩

theorem timeBound_quadratic (n rows : Nat) :
    timeBound n rows ≤ 26 * (rows + 1) ^ 2 * (n + 1) ^ 2 := by
  let W := (n + 1) ^ 2
  have hsingle : pairCost n + n ≤ 18 * W := by
    unfold pairCost RankPairTM.timeBound W
    nlinarith only [Nat.zero_le n, Nat.zero_le (n ^ 2)]
  have hrow : 4 * n + 6 ≤ 6 * W := by
    unfold W
    nlinarith only [Nat.zero_le n, Nat.zero_le (n ^ 2)]
  have hanchor : 4 * n + 6 + rows * (pairCost n + n) ≤ (6 + 18 * rows) * W := by
    calc
      _ ≤ 6 * W + rows * (18 * W) := Nat.add_le_add hrow (Nat.mul_le_mul_left _ hsingle)
      _ = _ := by ring
  have hrows : rows * (6 + 18 * rows) ≤ 24 * (rows + 1) ^ 2 := by
    nlinarith only [Nat.zero_le rows, Nat.zero_le (rows ^ 2)]
  calc
    timeBound n rows ≤ rows * ((6 + 18 * rows) * W) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left rows hanchor) _
    _ = (rows * (6 + 18 * rows)) * W + 2 := by rw [Nat.mul_assoc]
    _ ≤ 24 * (rows + 1) ^ 2 * W + 2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hrows) _
    _ ≤ 26 * (rows + 1) ^ 2 * W := by
      have hW : 1 ≤ W := by change 0 < (n + 1) ^ 2; positivity
      have hR : 1 ≤ (rows + 1) ^ 2 := by change 0 < (rows + 1) ^ 2; positivity
      have hp : 1 ≤ (rows + 1) ^ 2 * W := by
        calc
          1 = 1 * 1 := rfl
          _ ≤ _ := Nat.mul_le_mul hR hW
      rw [show 26 * (rows + 1) ^ 2 * W = 24 * (rows + 1) ^ 2 * W + 2 * ((rows + 1) ^ 2 * W) by ring]
      omega

/-- The quadratic pass through chronological pairs has a uniform
single-exponential clock for a decoded instance with a legal threshold. -/
theorem decoded_pairs_clock {input : List Bool} {I : ActualRankEncoding.Instance}
    (hd : ActualRankEncoding.readInstance input = some I) {k : Nat} (hk : k < 2 ^ I.queries) :
    timeBound I.queries (k + 1) ≤ 2 ^ (4 * input.length + 7) := by
  let L := input.length
  have hsize := ActualRankEncoding.readInstance_nodes hd
  have hq : I.queries ≤ L := by dsimp [L]; omega
  have hrows : k + 1 ≤ 2 ^ L := hk.trans_le (Nat.pow_le_pow_right (by decide) hq)
  have hW : I.queries + 1 ≤ 2 ^ L := (Nat.add_le_add_right hq 1).trans Nat.lt_two_pow_self
  have hR : k + 1 + 1 ≤ 2 ^ (L + 1) := by
    have hpos : 0 < (2 : Nat) ^ L := by positivity
    rw [pow_succ]
    omega
  have bound : 26 * (k + 1 + 1) ^ 2 * (I.queries + 1) ^ 2 ≤
      26 * (2 ^ (L + 1)) ^ 2 * (2 ^ L) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 26 (Nat.pow_le_pow_left hR 2)) (Nat.pow_le_pow_left hW 2)
  calc
    _ ≤ 26 * (2 ^ (L + 1)) ^ 2 * (2 ^ L) ^ 2 := (timeBound_quadratic I.queries (k + 1)).trans bound
    _ = 26 * 2 ^ (4 * L + 2) := by
      rw [Nat.mul_assoc 26, ← pow_mul, ← pow_mul, ← pow_add,
        show (L + 1) * 2 + L * 2 = 4 * L + 2 by omega]
    _ ≤ 2 ^ (4 * input.length + 7) := by
      change _ ≤ 2 ^ (4 * L + 7)
      rw [show 4 * L + 7 = 5 + (4 * L + 2) by omega, pow_add (2 : Nat) 5 (4 * L + 2)]
      exact Nat.mul_le_mul_right _ (show (26 : Nat) ≤ 2 ^ 5 by decide)

/-- Run the two verified passes on the same certificate. The chronological
pair pass starts with the witness tape restored by the row pass. -/
theorem run_certificate_contents (I : ActualRankEncoding.Instance) (signs bits : List Bool)
    (hSigns : signs.length = 2 * (I.queries * I.queries))
    (hs : ThresholdEncoding.readSigns I.queries signs = I.signs)
    (hk : I.threshold < 2 ^ I.queries) (hlen : bits.length = (I.threshold + 1) * I.queries) :
    ∃ rows pairs,
      Nonempty (EvalsToInTime RankRowsTM.machine.step
        (RankRowsTM.start I.queries (RankInstanceTM.instanceCode I) bits) (some rows)
        (RankRowsTM.timeBound I (I.threshold + 1))) ∧
      RankRowsTM.machine.step rows = none ∧
      Nonempty (EvalsToInTime machine.step (start I.queries signs (RankRowsTM.witnessTape rows))
        (some pairs) (timeBound I.queries (I.threshold + 1))) ∧
      machine.step pairs = none ∧
      (RankRowsTM.accepted rows && accepted pairs) =
        ThresholdEncoding.checkWitness I.threshold I.signs I.outputCircuit.eval
          (ActualRankEncoding.certifiedBit I) bits ∧
      witnessTape pairs = bits ∧ signTape pairs = signs := by
  obtain ⟨rows, runRows, endRows, verdictRows, tapeRows, _⟩ := RankRowsTM.run_raw_rows I I.threshold bits hk hlen
  obtain ⟨pairs, runPairs, endPairs, verdictPairs, tapePairs, signPairs⟩ :=
    run_raw_pairs I.threshold signs bits hSigns hk hlen
  rw [← tapeRows] at runPairs
  refine ⟨rows, pairs, runRows, endRows, runPairs, endPairs, ?_, tapePairs, signPairs⟩
  rw [verdictRows, verdictPairs, hs]
  simp only [ThresholdEncoding.checkWitness, hk, hlen, and_self, ite_true, RankRowsTM.check_split,
    chronologicalTest]

end NPOracle.RankPairsTM
