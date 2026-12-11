import Theoretical.Rank.RankPairTMModel
import Paper.CertificateVerifier
import Theoretical.Rank.RankHeaderTM

namespace NPOracle.RankPairTM

open Turing StateTransition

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
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hp⟩⟩

private def scanning (l : Label) (bad : Bool) (s : Stacks) : Cfg :=
  config (some l) { clear with bad := bad } s

private def pushMarks (negative : Bool) (marks : List Bool) (s : Stacks) : Stacks :=
  if negative then { s with negativeMarks := marks ++ s.negativeMarks }
  else { s with positiveMarks := marks ++ s.positiveMarks }

local macro "pair_step" : tactic =>
  `(tactic| simp [machine, config, stores, ready, scanning, instructions, jump, keepBad, reject, accept,
    pushMark, markStack, pushMarks, clear, FinTM2.step, TM2.step, TM2.stepAux, Function.update] <;>
    congr <;> funext k <;> cases k <;> rfl)

private theorem load_bit (s : Stacks) (x y : Bool) :
    machine.step (ready .loadPair { s with left := x :: s.left, right := y :: s.right }) =
      some (ready .loadPair { s with futureScratch := difference x y :: s.futureScratch }) := by
  pair_step

private theorem load_end (s : Stacks) :
    machine.step (ready .loadPair { s with left := [], right := [] }) =
      some (ready .makeForward { s with left := [], right := [] }) := by pair_step

private theorem forward_bit (s : Stacks) (d : Delta) :
    machine.step (ready .makeForward { s with futureScratch := d :: s.futureScratch }) =
      some (ready .makeForward { s with future := d :: s.future }) := by pair_step

private theorem forward_end (s : Stacks) :
    machine.step (ready .makeForward { s with futureScratch := [] }) =
      some (ready (.row false) { s with futureScratch := [] }) := by pair_step

private theorem row_start (s : Stacks) (negative : Bool) (d : Delta) :
    machine.step (ready (.row negative) { s with future := d :: s.future }) =
      some (scanning (.past negative) false { s with future := d :: s.future }) := by pair_step

private theorem row_end (s : Stacks) (negative : Bool) :
    machine.step (ready (.row negative) { s with future := [] }) =
      some (ready (if negative then .combine else .resetPast) { s with future := [] }) := by
  pair_step

private theorem past_bit (s : Stacks) (negative bad b : Bool) (d : Delta) :
    machine.step (scanning (.past negative) bad { s with past := d :: s.past, signs := b :: s.signs }) =
      some (scanning (.past negative) (bad || obstructs negative d b)
        { s with pastScratch := d :: s.pastScratch }) := by pair_step

private theorem past_end (s : Stacks) (negative bad : Bool) :
    machine.step (scanning (.past negative) bad { s with past := [] }) =
      some (scanning (.future negative) bad { s with past := [] }) := by pair_step

private theorem future_bit (s : Stacks) (negative bad b : Bool) (d : Delta) :
    machine.step (scanning (.future negative) bad { s with future := d :: s.future, signs := b :: s.signs }) =
      some (scanning (.future negative) bad { s with futureScratch := d :: s.futureScratch }) := by
  pair_step

private theorem future_end (s : Stacks) (negative bad : Bool) :
    machine.step (scanning (.future negative) bad { s with future := [] }) =
      some (scanning (.restoreFuture negative) bad { s with future := [] }) := by pair_step

private theorem restore_future_bit (s : Stacks) (negative bad : Bool) (d : Delta) :
    machine.step (scanning (.restoreFuture negative) bad { s with futureScratch := d :: s.futureScratch }) =
      some (scanning (.restoreFuture negative) bad { s with future := d :: s.future }) := by pair_step

private theorem restore_future_end (s : Stacks) (negative bad : Bool) :
    machine.step (scanning (.restoreFuture negative) bad { s with futureScratch := [] }) =
      some (scanning (.record negative) bad { s with futureScratch := [] }) := by pair_step

private theorem record_bit (s : Stacks) (negative bad : Bool) (d : Delta) :
    machine.step (scanning (.record negative) bad { s with future := d :: s.future }) =
      some (ready (.restorePast negative) (pushMarks negative [rowMark negative d bad]
        { s with past := d :: s.past })) := by cases negative <;> pair_step

private theorem restore_past_bit (s : Stacks) (negative : Bool) (d : Delta) :
    machine.step (ready (.restorePast negative) { s with pastScratch := d :: s.pastScratch }) =
      some (ready (.restorePast negative) { s with past := d :: s.past }) := by pair_step

private theorem restore_past_end (s : Stacks) (negative : Bool) :
    machine.step (ready (.restorePast negative) { s with pastScratch := [] }) =
      some (ready (.row negative) { s with pastScratch := [] }) := by pair_step

private theorem reset_bit (s : Stacks) (d : Delta) :
    machine.step (ready .resetPast { s with past := d :: s.past }) =
      some (ready .resetPast { s with futureScratch := d :: s.futureScratch }) := by pair_step

private theorem reset_end (s : Stacks) :
    machine.step (ready .resetPast { s with past := [] }) =
      some (ready .restart { s with past := [] }) := by pair_step

private theorem restart_bit (s : Stacks) (d : Delta) :
    machine.step (ready .restart { s with futureScratch := d :: s.futureScratch }) =
      some (ready .restart { s with future := d :: s.future }) := by pair_step

private theorem restart_end (s : Stacks) :
    machine.step (ready .restart { s with futureScratch := [] }) =
      some (ready (.row true) { s with futureScratch := [] }) := by pair_step

private theorem combine_bit (s : Stacks) (p q : Bool) :
    machine.step (ready .combine
      { s with positiveMarks := p :: s.positiveMarks, negativeMarks := q :: s.negativeMarks }) =
      some (if !p || q then ready .combine s else config none clear s) := by
  cases p <;> cases q <;> pair_step

private theorem combine_end (s : Stacks) :
    machine.step (ready .combine { s with positiveMarks := [], negativeMarks := [] }) =
      some (config none { clear with accepted := true }
        { s with positiveMarks := [], negativeMarks := [] }) := by pair_step

private def violations (negative : Bool) : List Delta → List Bool → Bool
  | d :: ds, b :: bs => obstructs negative d b || violations negative ds bs
  | _, _ => false

private theorem load_run (s : Stacks) (xs ys : List Bool) (h : xs.length = ys.length) :
    RunsIn (ready .loadPair { s with left := xs, right := ys })
      (ready .makeForward
        { s with
          left := []
          right := []
          futureScratch := (List.zipWith difference xs ys).reverse ++ s.futureScratch })
      (xs.length + 1) := by
  induction xs generalizing ys s with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp h.symm
    subst ys
    simpa using one (load_end s)
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have step := one (load_bit { s with left := xs, right := ys } x y)
      have run := ih { s with futureScratch := difference x y :: s.futureScratch } ys (by simpa using h)
      simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step run

private theorem forward_run (s : Stacks) (ds : List Delta) :
    RunsIn (ready .makeForward { s with futureScratch := ds })
      (ready (.row false) { s with futureScratch := [], future := ds.reverse ++ s.future })
      (ds.length + 1) := by
  induction ds generalizing s with
  | nil => simpa using one (forward_end s)
  | cons d ds ih =>
    have step := one (forward_bit { s with futureScratch := ds } d)
    have run := ih { s with future := d :: s.future }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step run

private theorem past_run (s : Stacks) (negative bad : Bool) (ds : List Delta) (bs : List Bool)
    (h : ds.length = bs.length) :
    RunsIn (scanning (.past negative) bad { s with past := ds, signs := bs ++ s.signs })
      (scanning (.past negative) (bad || violations negative ds bs)
        { s with past := [], pastScratch := ds.reverse ++ s.pastScratch }) ds.length := by
  induction ds generalizing s bs bad with
  | nil =>
    have hb : bs = [] := List.length_eq_zero_iff.mp h.symm
    subst bs
    simp only [List.nil_append, violations, Bool.or_false, List.reverse_nil, List.length_nil]
    exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have step := one (past_bit { s with past := ds, signs := bs ++ s.signs } negative bad b d)
      have run := ih { s with pastScratch := d :: s.pastScratch } (bad || obstructs negative d b) bs
        (by simpa using h)
      simpa [violations, Bool.or_assoc, List.reverse_cons, List.append_assoc, Nat.add_comm] using
        thenRun step run

private theorem future_run (s : Stacks) (negative bad : Bool) (ds : List Delta) (bs : List Bool)
    (h : ds.length = bs.length) :
    RunsIn (scanning (.future negative) bad { s with future := ds, signs := bs ++ s.signs })
      (scanning (.future negative) bad { s with future := [], futureScratch := ds.reverse ++ s.futureScratch })
      ds.length := by
  induction ds generalizing s bs with
  | nil =>
    have hb : bs = [] := List.length_eq_zero_iff.mp h.symm
    subst bs
    simp only [List.nil_append, List.reverse_nil, List.length_nil]
    exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have step := one (future_bit { s with future := ds, signs := bs ++ s.signs } negative bad b d)
      have run := ih { s with futureScratch := d :: s.futureScratch } bs (by simpa using h)
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using thenRun step run

private theorem restore_future_run (s : Stacks) (negative bad : Bool) (ds : List Delta) :
    RunsIn (scanning (.restoreFuture negative) bad { s with futureScratch := ds })
      (scanning (.record negative) bad { s with futureScratch := [], future := ds.reverse ++ s.future })
      (ds.length + 1) := by
  induction ds generalizing s with
  | nil => simpa using one (restore_future_end s negative bad)
  | cons d ds ih =>
    have step := one (restore_future_bit { s with futureScratch := ds } negative bad d)
    have run := ih { s with future := d :: s.future }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step run

private theorem restore_past_run (s : Stacks) (negative : Bool) (ds : List Delta) :
    RunsIn (ready (.restorePast negative) { s with pastScratch := ds })
      (ready (.row negative) { s with pastScratch := [], past := ds.reverse ++ s.past })
      (ds.length + 1) := by
  induction ds generalizing s with
  | nil => simpa using one (restore_past_end s negative)
  | cons d ds ih =>
    have step := one (restore_past_bit { s with pastScratch := ds } negative d)
    have run := ih { s with past := d :: s.past }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step run

private theorem reset_run (s : Stacks) (ds : List Delta) :
    RunsIn (ready .resetPast { s with past := ds })
      (ready .restart { s with past := [], futureScratch := ds.reverse ++ s.futureScratch })
      (ds.length + 1) := by
  induction ds generalizing s with
  | nil => simpa using one (reset_end s)
  | cons d ds ih =>
    have step := one (reset_bit { s with past := ds } d)
    have run := ih { s with futureScratch := d :: s.futureScratch }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step run

private theorem restart_run (s : Stacks) (ds : List Delta) :
    RunsIn (ready .restart { s with futureScratch := ds })
      (ready (.row true) { s with futureScratch := [], future := ds.reverse ++ s.future })
      (ds.length + 1) := by
  induction ds generalizing s with
  | nil => simpa using one (restart_end s)
  | cons d ds ih =>
    have step := one (restart_bit { s with futureScratch := ds } d)
    have run := ih { s with future := d :: s.future }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step run

private theorem scan_row (s : Stacks) (negative : Bool) (past : List Delta) (d : Delta)
    (rest : List Delta) (pre pad : List Bool)
    (hpre : past.length = pre.length) (hpad : (d :: rest).length = pad.length) :
    RunsIn
      (ready (.row negative)
        { s with
          signs := pre ++ pad ++ s.signs
          past := past
          future := d :: rest
          pastScratch := []
          futureScratch := [] })
      (ready (.row negative) (pushMarks negative [rowMark negative d (violations negative past pre)]
        { s with past := past ++ [d], future := rest, pastScratch := [], futureScratch := [] }))
      (2 * (pre.length + pad.length) + 6) := by
  let bad := violations negative past pre
  let blank : Stacks := { s with past := [], future := [], pastScratch := [], futureScratch := [] }
  let afterPast : Stacks := { blank with pastScratch := past.reverse, future := d :: rest, signs := pad ++ s.signs }
  let afterFuture : Stacks := { blank with pastScratch := past.reverse, futureScratch := (d :: rest).reverse }
  have beginRow := one (row_start
    { blank with past := past, future := rest, signs := pre ++ pad ++ s.signs } negative d)
  have readPast :
      RunsIn (scanning (.past negative) false
        { blank with past := past, future := d :: rest, signs := pre ++ pad ++ s.signs })
        (scanning (.past negative) bad afterPast) past.length := by
    simpa [afterPast, bad, blank, List.append_assoc] using
      past_run { blank with future := d :: rest, signs := pad ++ s.signs } negative false past pre hpre
  have finishPast := one (past_end afterPast negative bad)
  have readFuture :
      RunsIn (scanning (.future negative) bad afterPast)
        (scanning (.future negative) bad afterFuture) (d :: rest).length := by
    simpa [afterPast, afterFuture, blank] using
      future_run { blank with pastScratch := past.reverse } negative bad (d :: rest) pad hpad
  have finishFuture := one (future_end afterFuture negative bad)
  have restoreFuture :
      RunsIn (scanning (.restoreFuture negative) bad afterFuture)
        (scanning (.record negative) bad { blank with pastScratch := past.reverse, future := d :: rest })
        ((d :: rest).length + 1) := by
    simpa [afterFuture, blank, List.reverse_reverse] using
      restore_future_run { blank with pastScratch := past.reverse } negative bad (d :: rest).reverse
  have record := one (record_bit { blank with pastScratch := past.reverse, future := rest } negative bad d)
  have restorePast :
      RunsIn (ready (.restorePast negative)
        (pushMarks negative [rowMark negative d bad]
          { blank with pastScratch := past.reverse, future := rest, past := [d] }))
        (ready (.row negative) (pushMarks negative [rowMark negative d (violations negative past pre)]
          { s with past := past ++ [d], future := rest, pastScratch := [], futureScratch := [] }))
        (past.length + 1) := by
    have run := restore_past_run (pushMarks negative [rowMark negative d bad]
      { blank with future := rest, past := [d] }) negative past.reverse
    cases negative <;> simpa [blank, pushMarks, bad, List.reverse_reverse] using run
  exact widen
    (thenRun beginRow (thenRun readPast (thenRun finishPast (thenRun readFuture
      (thenRun finishFuture (thenRun restoreFuture (thenRun record restorePast))))))) (by omega)

private def collectMarks (negative : Bool) (past : List Delta) : List Delta → List (List Bool) → List Bool
  | d :: ds, row :: rows =>
    rowMark negative d (violations negative past (row.take past.length)) ::
      collectMarks negative (past ++ [d]) ds rows
  | _, _ => []

private theorem scan_pass (s : Stacks) (negative : Bool) (past future : List Delta)
    (rows : List (List Bool)) (width : Nat)
    (hrows : future.length = rows.length) (hwidth : past.length + future.length = width)
    (hrow : ∀ r ∈ rows, r.length = width) :
    RunsIn
      (ready (.row negative)
        { s with
          signs := rows.flatten ++ s.signs
          past := past
          future := future
          pastScratch := []
          futureScratch := [] })
      (ready (.row negative) (pushMarks negative (collectMarks negative past future rows).reverse
        { s with past := past ++ future, future := [], pastScratch := [], futureScratch := [] }))
      (future.length * (2 * width + 6)) := by
  induction future generalizing s past rows with
  | nil =>
    have hnil : rows = [] := List.length_eq_zero_iff.mp hrows.symm
    subst rows
    have run : RunsIn (ready (.row negative)
        { s with past := past, future := [], pastScratch := [], futureScratch := [] })
        (ready (.row negative)
          { s with past := past, future := [], pastScratch := [], futureScratch := [] }) 0 :=
      ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
    cases negative <;> simpa [collectMarks, pushMarks] using run
  | cons d future ih =>
    cases rows with
    | nil => simp at hrows
    | cons row rows =>
      let pre := row.take past.length
      let pad := row.drop past.length
      let mark := rowMark negative d (violations negative past pre)
      have hlen := hrow row (by simp)
      have hpre : past.length = pre.length :=
        (List.length_take_of_le (by omega)).symm
      have hpad : (d :: future).length = pad.length := by
        simp only [pad, List.length_drop]
        omega
      have hpaste : pre ++ pad = row := List.take_append_drop _ _
      have hclock : pre.length + pad.length = width := by
        have := congrArg List.length hpaste
        simpa [hlen] using this
      have first := scan_row { s with signs := rows.flatten ++ s.signs } negative past d future pre pad hpre hpad
      rw [hpaste, hclock] at first
      have rest := ih (pushMarks negative [mark] s) (past ++ [d]) rows
        (by simpa using hrows)
        (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
        (fun r hr => hrow r (List.mem_cons_of_mem _ hr))
      have clock : 2 * width + 6 + future.length * (2 * width + 6) =
          (d :: future).length * (2 * width + 6) := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        ac_rfl
      rw [← clock]
      cases negative <;>
        simpa [collectMarks, mark, pre, pushMarks, List.reverse_cons, List.append_assoc] using
          thenRun first rest

private def marksOkay : List Bool → List Bool → Bool
  | [], [] => true
  | p :: ps, q :: qs => (!p || q) && marksOkay ps qs
  | _, _ => false

private theorem combine_run (s : Stacks) (ps qs : List Bool) (h : ps.length = qs.length) :
    ∃ pRest qRest, pRest.length ≤ ps.length ∧ qRest.length ≤ qs.length ∧
      RunsIn (ready .combine { s with positiveMarks := ps, negativeMarks := qs })
        (config none { clear with accepted := marksOkay ps qs }
          { s with positiveMarks := pRest, negativeMarks := qRest }) (ps.length + 1) := by
  induction ps generalizing qs with
  | nil =>
    have hnil : qs = [] := List.length_eq_zero_iff.mp h.symm
    subst qs
    exact ⟨[], [], le_rfl, le_rfl, one (combine_end s)⟩
  | cons p ps ih =>
    cases qs with
    | nil => simp at h
    | cons q qs =>
      have first := one (combine_bit { s with positiveMarks := ps, negativeMarks := qs } p q)
      cases hb : (!p || q) with
      | false =>
        simp only [hb, Bool.false_eq_true] at first
        refine ⟨ps, qs, by simp, by simp, ?_⟩
        simpa [marksOkay, hb, clear] using widen first (show 1 ≤ (p :: ps).length + 1 by simp)
      | true =>
        simp only [hb] at first
        obtain ⟨pRest, qRest, hp, hq, run⟩ := ih qs (by simpa using h)
        rw [marksOkay, hb, Bool.true_and]
        exact ⟨pRest, qRest, by simp; omega, by simp; omega,
          by simpa [Nat.add_left_comm] using thenRun first run⟩

private def planeRows (rows width : Nat) (bits : List Bool) : List (List Bool) :=
  List.ofFn fun i : Fin rows => (bits.drop (i.val * width)).take width

private theorem flatten_plane (rows width : Nat) (bits : List Bool) :
    (planeRows rows width bits).flatten = bits.take (rows * width) := by
  induction rows generalizing bits with
  | zero => simp [planeRows]
  | succ rows ih =>
    unfold planeRows
    rw [List.ofFn_succ, List.flatten_cons]
    simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Fin.val_succ, Nat.add_mul,
      Nat.one_mul]
    rw [Nat.add_comm (rows * width), List.take_add, ← ih]
    simp [planeRows, Nat.add_comm width]

private theorem plane_row_width {count width : Nat} {bits : List Bool}
    (hlen : count * width ≤ bits.length) (row : List Bool) (hr : row ∈ planeRows count width bits) :
    row.length = width := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  refine List.length_take_of_le ?_
  have hm := Nat.mul_le_mul_right width (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hm
  rw [List.length_drop]
  omega

private theorem zip_pair {n : Nat} (x y : Transcript n) :
    List.zipWith difference (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => difference (x i) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

private theorem collect_ofFn {n : Nat} (negative : Bool) (past : List Delta) (ds : Fin n → Delta)
    (rows : Fin n → List Bool) :
    collectMarks negative past (List.ofFn ds) (List.ofFn rows) =
      List.ofFn (fun i => rowMark negative (ds i) (violations negative
        (past ++ (List.ofFn ds).take i.val) ((rows i).take (past.length + i.val)))) := by
  induction n generalizing past with
  | zero => simp [collectMarks]
  | succ n ih =>
    rw [List.ofFn_succ (f := ds), List.ofFn_succ (f := rows), collectMarks, List.ofFn_succ, ih]
    simp [List.append_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem marksOkay_append {p q : List Bool} (h : p.length = q.length) (r s : List Bool) :
    marksOkay (p ++ r) (q ++ s) = (marksOkay p q && marksOkay r s) := by
  induction p generalizing q with
  | nil =>
    have hq : q = [] := List.length_eq_zero_iff.mp h.symm
    subst q
    rfl
  | cons b p ih =>
    cases q with
    | nil => simp at h
    | cons c q =>
      simp only [List.cons_append, marksOkay, ih (by simpa using h), Bool.and_assoc]

private theorem marksOkay_reverse {p q : List Bool} (h : p.length = q.length) :
    marksOkay p.reverse q.reverse = marksOkay p q := by
  induction p generalizing q with
  | nil =>
    have hq : q = [] := List.length_eq_zero_iff.mp h.symm
    subst q
    rfl
  | cons b p ih =>
    cases q with
    | nil => simp at h
    | cons c q =>
      have htail : p.length = q.length := by simpa using h
      have hrev : p.reverse.length = q.reverse.length := by simpa using htail
      simp [List.reverse_cons, marksOkay_append hrev, ih htail, marksOkay, Bool.and_comm]

private theorem marksOkay_ofFn {n : Nat} (p q : Fin n → Bool) :
    marksOkay (List.ofFn p) (List.ofFn q) = true ↔ ∀ i, p i = true → q i = true := by
  induction n with
  | zero => simp [marksOkay]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, marksOkay, Bool.and_eq_true, ih, Fin.forall_fin_succ]
    have head := CertificateVerifier.implies_true (p 0) (q 0)
    unfold CertificateVerifier.implies at head
    rw [head]

private theorem violations_spec (negative : Bool) (ds : List Delta) (bs : List Bool)
    (h : ds.length ≤ bs.length) :
    violations negative ds bs = true ↔ ∃ j < ds.length,
      obstructs negative (ds[j]?.getD .same) (bs[j]?.getD false) = true := by
  induction ds generalizing bs with
  | nil => simp [violations]
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      rw [violations, Bool.or_eq_true, ih bs (by simpa using h)]
      constructor
      · rintro (hb | ⟨j, hj, hb⟩)
        · exact ⟨0, by simp, hb⟩
        · exact ⟨j + 1, by simpa using hj, hb⟩
      · rintro ⟨(_ | j), hj, hb⟩
        · exact Or.inl hb
        · exact Or.inr ⟨j, by simpa using hj, hb⟩

private def rowViolations {n : Nat} (negative : Bool) (ds : Fin n → Delta)
    (bits : List Bool) (i : Fin n) : Bool :=
  violations negative ((List.ofFn ds).take i.val) (((bits.drop (i.val * n)).take n).take i.val)

private theorem row_violations_spec {n : Nat} (negative : Bool) (ds : Fin n → Delta)
    (bits : List Bool) (hb : n * n ≤ bits.length) (i : Fin n) :
    rowViolations negative ds bits i = true ↔ ∃ j : Fin i.val,
      obstructs negative (ds ⟨j.val, j.isLt.trans i.isLt⟩) (ThresholdEncoding.readSign n bits i j) = true := by
  have hrow : ((bits.drop (i.val * n)).take n).length = n :=
    plane_row_width hb _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hd : ((List.ofFn ds).take i.val).length = i.val :=
    List.length_take_of_le (by simp)
  have hs : (((bits.drop (i.val * n)).take n).take i.val).length = i.val :=
    List.length_take_of_le (by rw [hrow]; exact i.isLt.le)
  unfold rowViolations
  rw [violations_spec negative _ _ (by rw [hd, hs]), hd]
  have entry (j : Nat) (hj : j < i.val) :
      obstructs negative (((List.ofFn ds).take i.val)[j]?.getD .same)
        ((((bits.drop (i.val * n)).take n).take i.val)[j]?.getD false) =
      obstructs negative (ds ⟨j, hj.trans i.isLt⟩) (ThresholdEncoding.readSign n bits i ⟨j, hj⟩) := by
    rw [List.getElem?_take_of_lt hj, List.getElem?_ofFn, dite_eq_left (hj.trans i.isLt), Option.getD_some,
      List.getElem?_take_of_lt hj, List.getElem?_take_of_lt (hj.trans i.isLt), List.getElem?_drop]
    simp only [ThresholdEncoding.readSign, ThresholdEncoding.readTable, finProdFinEquiv_apply_val,
      List.getD_eq_getElem?_getD]
    rw [Nat.mul_comm i.val n, Nat.add_comm]
  exact ⟨fun ⟨j, hj, he⟩ => ⟨⟨j, hj⟩, (entry j hj).symm ▸ he⟩,
    fun ⟨j, he⟩ => ⟨j.val, j.isLt, entry j.val j.isLt ▸ he⟩⟩

private theorem positive_coord (a b bit : Bool) :
    obstructs false (difference a b) bit = false ↔ (bit = true → a = true → b = true) := by
  cases a <;> cases b <;> cases bit <;> decide

private theorem negative_coord (a b bit : Bool) :
    obstructs true (difference a b) bit = false ↔ (bit = true → b = true → a = true) := by
  cases a <;> cases b <;> cases bit <;> decide

private theorem false_iff (b : Bool) : b = false ↔ ¬ b = true := by cases b <;> decide

private theorem true_iff (b : Bool) : b = true ↔ ¬ b = false := by cases b <;> decide

private theorem marks_semantics {n : Nat} (pos neg : List Bool) (hp : pos.length = n * n)
    (hn : neg.length = n * n) (x y : Transcript n) :
    let ds := fun i => difference (x i) (y i)
    marksOkay (collectMarks false [] (List.ofFn ds) (planeRows n n pos))
      (collectMarks true [] (List.ofFn ds) (planeRows n n neg)) =
      CertificateVerifier.pairTest (ThresholdEncoding.readSigns n (pos ++ neg)) x y := by
  dsimp only
  unfold planeRows
  rw [collect_ofFn, collect_ofFn]
  simp only [List.nil_append, List.length_nil, Nat.zero_add]
  let G := ThresholdEncoding.readSigns n (pos ++ neg)
  let ds := fun i => difference (x i) (y i)
  change marksOkay (List.ofFn (fun i => rowMark false (ds i) (rowViolations false ds pos i)))
    (List.ofFn (fun i => rowMark true (ds i) (rowViolations true ds neg i))) =
    CertificateVerifier.pairTest G x y
  apply Bool.eq_iff_iff.mpr
  rw [marksOkay_ofFn, CertificateVerifier.pair_correct]
  have posRead (i : Fin n) (j : Fin i.val) : G.positive i j = ThresholdEncoding.readSign n pos i j := by
    change ThresholdEncoding.readSign n (pos ++ neg) i j = _
    rw [RankHeaderTM.read_sign_append pos neg hp]
  have negRead (i : Fin n) (j : Fin i.val) : G.negative i j = ThresholdEncoding.readSign n neg i j := by
    change ThresholdEncoding.readSign n ((pos ++ neg).drop (n * n)) i j = _
    rw [← hp, List.drop_append_length]
  have pOK (i : Fin n) : rowViolations false ds pos i = false ↔
      ∀ j, G.graph.pos i j → history x i j = true → history y i j = true := by
    rw [false_iff, row_violations_spec false ds pos hp.ge]
    simp only [not_exists, ← false_iff, ds, positive_coord, CertificateVerifier.Signs.graph, posRead, history]
  have nOK (i : Fin n) : rowViolations true ds neg i = false ↔
      ∀ j, G.graph.neg i j → history y i j = true → history x i j = true := by
    rw [false_iff, row_violations_spec true ds neg hn.ge]
    simp only [not_exists, ← false_iff, ds, negative_coord, CertificateVerifier.Signs.graph, negRead, history]
  have mark (i : Fin n) :
      rowMark false (ds i) (rowViolations false ds pos i) = true ↔
      x i = true ∧ y i = false ∧ rowViolations false ds pos i = false := by
    cases hx : x i <;> cases hy : y i <;> simp [rowMark, ds, difference, hx, hy]
  unfold Compatible
  apply forall_congr'
  intro i
  rw [mark i, show rowMark true (ds i) (rowViolations true ds neg i) = rowViolations true ds neg i by rfl,
    true_iff (rowViolations true ds neg i), pOK, nOK, LocalLE, forall_and]
  cases y i <;> tauto

private theorem run_pair_frame {n : Nat} (pos neg suffix : List Bool) (hp : pos.length = n * n)
    (hn : neg.length = n * n) (x y : Transcript n) :
    ∃ ps qs, ps.length ≤ n ∧ qs.length ≤ n ∧
      RunsIn (start (pos ++ neg ++ suffix) x y)
        (final suffix (List.ofFn fun i => difference (x i) (y i)) ps qs
          (CertificateVerifier.pairTest (ThresholdEncoding.readSigns n (pos ++ neg)) x y)) (timeBound n) := by
  let ds := fun i => difference (x i) (y i)
  let diffs := List.ofFn ds
  let positives := planeRows n n pos
  let negatives := planeRows n n neg
  let pm := collectMarks false [] diffs positives
  let nm := collectMarks true [] diffs negatives
  let init : Stacks := { signs := pos ++ neg ++ suffix }
  have hd : diffs.length = n := List.length_ofFn
  have hpos : positives.flatten = pos := by
    simp only [positives, flatten_plane, ← hp, List.take_length]
  have hneg : negatives.flatten = neg := by
    simp only [negatives, flatten_plane, ← hn, List.take_length]
  have hpm : pm.length = n := by unfold pm positives; rw [planeRows, collect_ofFn, List.length_ofFn]
  have hnm : nm.length = n := by unfold nm negatives; rw [planeRows, collect_ofFn, List.length_ofFn]
  have loadPair :
      RunsIn (start (pos ++ neg ++ suffix) x y) (ready .makeForward { init with futureScratch := diffs.reverse })
        (n + 1) := by
    simpa [init, start, diffs, ds, zip_pair] using
      load_run init (List.ofFn x) (List.ofFn y) (by simp)
  have makeForward :
      RunsIn (ready .makeForward { init with futureScratch := diffs.reverse })
        (ready (.row false) { init with future := diffs }) (n + 1) := by
    simpa [init, hd] using forward_run init diffs.reverse
  let afterPos : Stacks := { signs := neg ++ suffix, past := diffs, positiveMarks := pm.reverse }
  have firstPass :
      RunsIn (ready (.row false) { init with future := diffs })
        (ready (.row false) afterPos) (n * (2 * n + 6)) := by
    have run := scan_pass { signs := neg ++ suffix } false [] diffs positives n
      (by simp [hd, positives, planeRows]) (by simp [hd]) (plane_row_width hp.ge)
    simpa [init, afterPos, pm, hpos, hd, pushMarks, List.append_assoc] using run
  have finishPos : RunsIn (ready (.row false) afterPos) (ready .resetPast afterPos) 1 :=
    one (row_end afterPos false)
  let between : Stacks := { signs := neg ++ suffix, positiveMarks := pm.reverse }
  have reset :
      RunsIn (ready .resetPast afterPos) (ready .restart { between with futureScratch := diffs.reverse }) (n + 1) := by
    simpa [afterPos, between, hd] using reset_run between diffs
  have restart :
      RunsIn (ready .restart { between with futureScratch := diffs.reverse })
        (ready (.row true) { between with future := diffs }) (n + 1) := by
    simpa [hd, between] using restart_run between diffs.reverse
  let afterNeg : Stacks := { signs := suffix, past := diffs, positiveMarks := pm.reverse, negativeMarks := nm.reverse }
  have secondPass :
      RunsIn (ready (.row true) { between with future := diffs })
        (ready (.row true) afterNeg) (n * (2 * n + 6)) := by
    have run := scan_pass { signs := suffix, positiveMarks := pm.reverse } true [] diffs negatives n
      (by simp [hd, negatives, planeRows]) (by simp [hd]) (plane_row_width hn.ge)
    simpa [between, afterNeg, nm, hneg, hd, pushMarks] using run
  have finishNeg : RunsIn (ready (.row true) afterNeg) (ready .combine afterNeg) 1 :=
    one (row_end afterNeg true)
  obtain ⟨ps, qs, hpRest, hqRest, run⟩ := combine_run { signs := suffix, past := diffs }
    pm.reverse nm.reverse (by simp [hpm, hnm])
  have last : RunsIn (ready .combine afterNeg) (final suffix diffs ps qs (marksOkay pm.reverse nm.reverse))
      (n + 1) := by simpa [afterNeg, hpm, final] using run
  have all := thenRun loadPair (thenRun makeForward (thenRun firstPass (thenRun finishPos
    (thenRun reset (thenRun restart (thenRun secondPass (thenRun finishNeg last)))))))
  have verdict : marksOkay pm.reverse nm.reverse =
      CertificateVerifier.pairTest (ThresholdEncoding.readSigns n (pos ++ neg)) x y :=
    (marksOkay_reverse (hpm.trans hnm.symm)).trans (marks_semantics pos neg hp hn x y)
  rw [verdict] at all
  exact ⟨ps, qs, by simpa [hpm] using hpRest, by simpa [hnm] using hqRest,
    widen all (by unfold timeBound; omega)⟩

/-- From two equal-width transcript tapes and the two raw sign planes,
the machine halts with the certificate verifier's pair test. Bits beyond
the two planes remain on the sign tape. -/
theorem run_pair {n : Nat} (pos neg suffix : List Bool) (hp : pos.length = n * n)
    (hn : neg.length = n * n) (x y : Transcript n) :
    ∃ c, RunsIn (start (pos ++ neg ++ suffix) x y) c (timeBound n) ∧
      machine.step c = none ∧
      accepted c = CertificateVerifier.pairTest (ThresholdEncoding.readSigns n (pos ++ neg)) x y ∧
      signTape c = suffix := by
  obtain ⟨ps, qs, _, _, run⟩ := run_pair_frame pos neg suffix hp hn x y
  exact ⟨_, run, rfl, rfl, rfl⟩

/-- The comparison uses precisely the bits of the two sign tables, allowing
arbitrary padding within the tables and an arbitrary trailing bitstring. -/
theorem run_raw_pair {n : Nat} (bits : List Bool) (h : 2 * (n * n) ≤ bits.length) (x y : Transcript n) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start bits x y) (some c) (timeBound n)) ∧
      machine.step c = none ∧
      accepted c = CertificateVerifier.pairTest (ThresholdEncoding.readSigns n bits) x y ∧
      signTape c = bits.drop (2 * (n * n)) := by
  let pos := bits.take (n * n)
  let rest := bits.drop (n * n)
  let neg := rest.take (n * n)
  let suffix := rest.drop (n * n)
  have hp : pos.length = n * n := List.length_take_of_le (by omega)
  have hn : neg.length = n * n := List.length_take_of_le (by
    simp only [rest, List.length_drop]
    omega)
  have hsplit : pos ++ neg ++ suffix = bits := by
    rw [List.append_assoc]
    change pos ++ (rest.take (n * n) ++ rest.drop (n * n)) = bits
    rw [List.take_append_drop]
    exact List.take_append_drop _ _
  have hsign : bits.take (2 * (n * n)) = pos ++ neg := by
    rw [show 2 * (n * n) = n * n + n * n by omega, List.take_add]
  have htail : suffix = bits.drop (2 * (n * n)) := by
    simp only [suffix, rest, List.drop_drop, Nat.two_mul]
  obtain ⟨c, run, halt, verdict, tape⟩ := run_pair pos neg suffix hp hn x y
  rw [hsplit] at run
  rw [← hsign, RankHeaderTM.read_signs_take] at verdict
  exact ⟨c, run, halt, verdict, tape.trans htail⟩

/-- With exactly two sign planes, the halted comparison leaves only
the differences and the remaining comparison marks on its work tapes. -/
theorem run_pair_resettable {n : Nat} (signs : List Bool) (h : signs.length = 2 * (n * n))
    (x y : Transcript n) :
    ∃ ps qs, ps.length ≤ n ∧ qs.length ≤ n ∧
      Nonempty (EvalsToInTime machine.step (start signs x y)
        (some (final [] (List.ofFn fun i => difference (x i) (y i)) ps qs
          (CertificateVerifier.pairTest (ThresholdEncoding.readSigns n signs) x y))) (timeBound n)) := by
  let p := signs.take (n * n)
  let q := signs.drop (n * n)
  have hp : p.length = n * n := List.length_take_of_le (by omega)
  have hn : q.length = n * n := by simp [q, h]; omega
  have split : p ++ q = signs := List.take_append_drop _ _
  simpa only [List.append_nil, split] using run_pair_frame p q [] hp hn x y

end NPOracle.RankPairTM
