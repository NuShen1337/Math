import Theoretical.Rank.RankRowsTMModel
import Theoretical.Rank.RankRowTM
import Theoretical.Machines.Core.ThresholdEncoding

namespace NPOracle.RankRowsTM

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
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private def rowImage (v : Verdict) (s : Stacks) (c : RankRowTM.Cfg) : Cfg :=
  config (some (c.l.elim .afterRow Label.row)) { status v with row := c.var } s c.stk

private theorem row_update (s : Stacks) (r : ∀ k, List (RankRowTM.Alphabet k)) (k : RankRowTM.Stack)
    (w : List (RankRowTM.Alphabet k)) :
    Function.update (stores s r) (.row k) w = stores s (Function.update r k w) := by
  funext j
  cases j with
  | row j =>
    by_cases h : j = k
    · subst j; simp [stores]
    · have ne : Stack.row j ≠ .row k := fun h' => h (Stack.row.inj h')
      simp [stores, Function.update_of_ne ne, Function.update_of_ne h]
  | witness | seen | width | reversed => simp [stores, Function.update]

private theorem row_aux (v : Verdict) (s : Stacks) (q : RankRowTM.Code)
    (r : RankRowTM.Register) (e : ∀ k, List (RankRowTM.Alphabet k)) :
    TM2.stepAux (liftRow q) { status v with row := r } (stores s e) =
      rowImage v s (TM2.stepAux q r e) := by
  induction q generalizing r e with
  | push k f q ih =>
    simp only [liftRow, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftRow q) _) (row_update s e k (f r :: e k))).trans (ih _ _)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftRow, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftRow q) _) (row_update s e k (e k).tail)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f p q hp hq => cases hf : f r <;> simp [liftRow, TM2.stepAux, hf, hp, hq] <;> rfl
  | goto f => rfl
  | halt => rfl

private theorem row_step_lift (v : Verdict) (s : Stacks) {a b : RankRowTM.Cfg}
    (h : RankRowTM.machine.step a = some b) :
    machine.step (rowImage v s a) = some (rowImage v s b) := by
  cases a with
  | mk l r e =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (RankRowTM.instructions l) r e) = some b at h
      cases h
      exact congrArg some (row_aux v s (RankRowTM.instructions l) r e)

private def firstCheck (v : Verdict) (word : List Bool) : Verdict :=
  { v with okay := v.okay && (v.previous.isSome || word.all (!·)) }

private def addOutput (v : Verdict) (legal out : Bool) : Verdict :=
  ⟨v.okay && legal && alternatesWith v.previous out, some out⟩

local macro "rows_step" : tactic =>
  `(tactic| simp [machine, config, stores, ready, rowImage, status, instructions, jump, reject,
    firstCheck, addOutput, RankRowTM.start, RankRowTM.final, RankRowTM.config, RankRowTM.stores,
    RankRowTM.status, RankRowTM.withEval, CircuitEvalTM.config, Option.elim, FinTM2.step, TM2.step, TM2.stepAux,
    Function.update] <;> congr <;> funext k <;> cases k with
    | row j => cases j <;> rfl
    | witness | seen | width | reversed => rfl)

private theorem begin_nonempty (s : Stacks) (v : Verdict) (b : Bool) (program : List RankInstanceTM.Token) :
    machine.step (ready .next v { s with witness := b :: s.witness, width := () :: s.width } program) =
      some (ready .readWord v { s with witness := b :: s.witness, width := () :: s.width } program) := by
  rows_step

private theorem begin_empty (s : Stacks) (v : Verdict) (program : List RankInstanceTM.Token)
    (h : v.previous = none) :
    machine.step (ready .next v { s with witness := [] } program) =
      some (ready .readWord v { s with witness := [] } program) := by
  rcases v with ⟨ok, previous⟩
  cases h
  rcases s with ⟨witness, seen, (_ | ⟨⟨⟩, width⟩), reversed⟩ <;> rows_step

private theorem end_rows (s : Stacks) (ok b : Bool) (program : List RankInstanceTM.Token) :
    machine.step (ready .next ⟨ok, some b⟩ { s with witness := [] } program) =
      some (ready .restoreWitness ⟨ok, some b⟩ { s with witness := [] } program) := by rows_step

private theorem read_bit (s : Stacks) (v : Verdict) (b : Bool) (program : List RankInstanceTM.Token) :
    machine.step (ready .readWord v { s with witness := b :: s.witness, width := () :: s.width } program) =
      some (ready .readWord (firstCheck v [b]) { s with seen := b :: s.seen, reversed := b :: s.reversed } program) := by
  rows_step

private theorem read_end (s : Stacks) (v : Verdict) (program : List RankInstanceTM.Token) :
    machine.step (ready .readWord v { s with width := [] } program) =
      some (ready .prepareWord v { s with width := [] } program) := by rows_step

private theorem prepare_bit (s : Stacks) (v : Verdict) (b : Bool) (program : List RankInstanceTM.Token)
    (word : List Bool) :
    machine.step (ready .prepareWord v { s with reversed := b :: s.reversed } program word) =
      some (ready .prepareWord v { s with width := () :: s.width } program (b :: word)) := by rows_step

private theorem prepare_end (s : Stacks) (v : Verdict) (program : List RankInstanceTM.Token)
    (word : List Bool) :
    machine.step (ready .prepareWord v { s with reversed := [] } program word) =
      some (rowImage v { s with reversed := [] } (RankRowTM.start program word)) := by rows_step

private theorem row_tapes (program : List RankInstanceTM.Token) (word : List Bool) (legal out : Bool) :
    (RankRowTM.final program word legal out).stk = (RankRowTM.start program word).stk := by
  funext k
  cases k with
  | evaluator k => cases k <;> rfl
  | fields | seen | unread | prior | priorScratch | reverseCode => rfl

private theorem output_step (s : Stacks) (v : Verdict) (program : List RankInstanceTM.Token) (word : List Bool)
    (legal out : Bool) :
    machine.step (rowImage v s (RankRowTM.final program word legal out)) =
      some (ready .clearRow (addOutput v legal out) s program word) := by
  unfold rowImage
  rw [row_tapes]
  rows_step

private theorem clear_bit (s : Stacks) (v : Verdict) (b : Bool) (program : List RankInstanceTM.Token)
    (word : List Bool) :
    machine.step (ready .clearRow v s program (b :: word)) = some (ready .clearRow v s program word) := by
  rows_step

private theorem clear_end (s : Stacks) (v : Verdict) (program : List RankInstanceTM.Token) :
    machine.step (ready .clearRow v s program) = some (ready .next v s program) := by rows_step

private theorem restore_bit (s : Stacks) (v : Verdict) (b : Bool) (program : List RankInstanceTM.Token) :
    machine.step (ready .restoreWitness v { s with seen := b :: s.seen } program) =
      some (ready .restoreWitness v { s with witness := b :: s.witness } program) := by rows_step

private theorem restore_end (s : Stacks) (v : Verdict) (program : List RankInstanceTM.Token) :
    machine.step (ready .restoreWitness v { s with seen := [] } program) =
      some (config none (status v) { s with seen := [] } (RankRowTM.start program []).stk) := by rows_step

private theorem firstCheck_cons (v : Verdict) (b : Bool) (bs : List Bool) :
    firstCheck (firstCheck v [b]) bs = firstCheck v (b :: bs) := by
  rcases v with ⟨ok, previous⟩
  cases previous <;> simp [firstCheck, Bool.and_assoc]

private theorem read_run (s : Stacks) (v : Verdict) (bits : List Bool) (program : List RankInstanceTM.Token) :
    RunsIn (ready .readWord v { s with witness := bits ++ s.witness, width := List.replicate bits.length () } program)
      (ready .prepareWord (firstCheck v bits)
        { s with width := [], seen := bits.reverse ++ s.seen, reversed := bits.reverse ++ s.reversed } program)
      (bits.length + 1) := by
  induction bits generalizing s v with
  | nil => simpa [firstCheck] using one (read_end s v program)
  | cons b bits ih =>
    have head := one (read_bit { s with witness := bits ++ s.witness, width := List.replicate bits.length () }
      v b program)
    have rest := ih { s with seen := b :: s.seen, reversed := b :: s.reversed } (firstCheck v [b])
    simpa [List.replicate_succ, List.reverse_cons, List.append_assoc, Nat.add_left_comm, firstCheck_cons] using
      thenRun head rest

private theorem prepare_run (s : Stacks) (v : Verdict) (bits : List Bool) (program : List RankInstanceTM.Token)
    (word : List Bool) :
    RunsIn (ready .prepareWord v { s with reversed := bits } program word)
      (rowImage v { s with reversed := [], width := List.replicate bits.length () ++ s.width }
        (RankRowTM.start program (bits.reverse ++ word))) (bits.length + 1) := by
  induction bits generalizing s word with
  | nil => simpa using one (prepare_end s v program word)
  | cons b bits ih =>
    have head := one (prepare_bit { s with reversed := bits } v b program word)
    have rest := ih { s with width := () :: s.width } (b :: word)
    have grow : List.replicate bits.length () ++ () :: s.width =
        List.replicate (bits.length + 1) () ++ s.width := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have run := thenRun head rest
    dsimp only at run
    rw [grow] at run
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using run

private theorem clear_run (s : Stacks) (v : Verdict) (program : List RankInstanceTM.Token) (word : List Bool) :
    RunsIn (ready .clearRow v s program word) (ready .next v s program) (word.length + 1) := by
  induction word with
  | nil => exact one (clear_end s v program)
  | cons b word ih =>
    simpa [Nat.add_left_comm] using thenRun (one (clear_bit s v b program word)) ih

private theorem restore_run (s : Stacks) (v : Verdict) (program : List RankInstanceTM.Token) (seen : List Bool) :
    RunsIn (ready .restoreWitness v { s with seen := seen } program)
      (config none (status v) { s with seen := [], witness := seen.reverse ++ s.witness }
        (RankRowTM.start program []).stk) (seen.length + 1) := by
  induction seen generalizing s with
  | nil => simpa using one (restore_end s v program)
  | cons b seen ih =>
    have head := one (restore_bit { s with seen := seen } v b program)
    have rest := ih { s with witness := b :: s.witness }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun head rest

private def advance (I : ActualRankEncoding.Instance) (v : Verdict) (x : Transcript I.queries) : Verdict :=
  addOutput (firstCheck v (List.ofFn x)) (ActualRankEncoding.certifiedBit I x) (I.outputCircuit.eval x)

private theorem run_word (I : ActualRankEncoding.Instance) (x : Transcript I.queries) (v : Verdict) (s : Stacks)
    (h : 0 < I.queries ∨ (s.witness = [] ∧ v.previous = none)) :
    RunsIn (ready .next v
      { s with witness := List.ofFn x ++ s.witness, reversed := [], width := List.replicate I.queries () }
      (RankInstanceTM.instanceCode I))
      (ready .next (advance I v x)
        { s with seen := (List.ofFn x).reverse ++ s.seen, reversed := [], width := List.replicate I.queries () }
        (RankInstanceTM.instanceCode I))
      (RankRowTM.timeBound I + 3 * I.queries + 5) := by
  let n := I.queries
  let word := List.ofFn x
  let program := RankInstanceTM.instanceCode I
  have hlen : word.length = n := List.length_ofFn
  let frame : Stacks := { s with reversed := [], width := List.replicate n () }
  let st : Stacks := { frame with witness := word ++ s.witness }
  have enter : RunsIn (ready .next v st program) (ready .readWord v st program) 1 := by
    by_cases hq : n = 0
    · obtain ⟨hs, hp⟩ := h.resolve_left (by change n = 0 at hq; omega)
      have hw : word = [] := List.length_eq_zero_iff.mp (hlen.trans hq)
      simpa only [st, frame, hs, hw, List.nil_append] using one (begin_empty frame v program hp)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hq
      have hw : word ≠ [] := by intro he; rw [he, List.length_nil] at hlen; omega
      obtain ⟨b, bits, e⟩ := List.exists_cons_of_ne_nil hw
      have he := one (begin_nonempty { frame with witness := bits ++ s.witness, width := List.replicate m () }
        v b program)
      simpa only [st, frame, e, List.cons_append, hm, List.replicate_succ] using he
  let loaded : Stacks := { frame with seen := word.reverse ++ s.seen }
  have read := read_run frame v word program
  have prepare := prepare_run { loaded with width := [] } (firstCheck v word) word.reverse program []
  have eval := map_timed_run (rowImage (firstCheck v word) loaded) (fun _ _ => row_step_lift _ _)
    (RankRowTM.run_row I x).1
  have result := one (output_step loaded (firstCheck v word) program word
    (ActualRankEncoding.certifiedBit I x) (I.outputCircuit.eval x))
  have finish := clear_run loaded (advance I v x) program word
  dsimp only [frame, loaded] at read prepare
  simp only [hlen, List.append_nil] at read
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, hlen] at prepare
  have run := thenRun (thenRun (thenRun (thenRun (thenRun enter read) prepare) eval) result) finish
  have time : 1 + (n + 1) + (n + 1) + RankRowTM.timeBound I + 1 + (word.length + 1) =
      RankRowTM.timeBound I + 3 * n + 5 := by rw [hlen]; omega
  simpa only [time, loaded, st, frame, program, word, n] using run

def encodeWords {n : Nat} (words : List (Transcript n)) : List Bool :=
  words.flatMap fun x => List.ofFn x

theorem length_words {n : Nat} (words : List (Transcript n)) :
    (encodeWords words).length = words.length * n := by
  induction words with
  | nil => simp [encodeWords]
  | cons x rest ih =>
    simp only [encodeWords, List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons,
      Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

private theorem run_words (I : ActualRankEncoding.Instance) (words : List (Transcript I.queries)) (v : Verdict)
    (seen : List Bool) (h : 0 < I.queries ∨ words = [] ∨ ∃ x, words = [x] ∧ v.previous = none) :
    RunsIn (ready .next v
      { width := List.replicate I.queries (), witness := encodeWords words, seen := seen }
      (RankInstanceTM.instanceCode I))
      (ready .next (words.foldl (advance I) v)
        { width := List.replicate I.queries (), seen := (encodeWords words).reverse ++ seen }
        (RankInstanceTM.instanceCode I))
      (words.length * (RankRowTM.timeBound I + 3 * I.queries + 5)) := by
  induction words generalizing seen v with
  | nil =>
    simp only [encodeWords, List.flatMap_nil, List.foldl_nil, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_mul]
    exact ⟨EvalsToInTime.refl machine.step _⟩
  | cons x xs ih =>
    have shape : 0 < I.queries ∨ (xs = [] ∧ v.previous = none) := by
      rcases h with hp | hn | ⟨w, he, hv⟩
      · exact Or.inl hp
      · cases hn
      · exact Or.inr ⟨(List.cons.inj he).2, hv⟩
    have first := run_word I x v { witness := encodeWords xs, seen := seen }
      (shape.imp_right (fun ⟨hx, hv⟩ => ⟨by simp [hx, encodeWords], hv⟩))
    have rest := ih (advance I v x) ((List.ofFn x).reverse ++ seen)
      (shape.imp_right (fun hx => Or.inl hx.1))
    have run := thenRun first rest
    let c := RankRowTM.timeBound I + 3 * I.queries + 5
    have clock : c + xs.length * c = (x :: xs).length * c := by
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm c]
    dsimp only [c] at clock
    rw [clock] at run
    simpa only [encodeWords, List.flatMap_cons, List.reverse_append, List.append_assoc, List.foldl_cons] using run

private theorem final_output_exists (I : ActualRankEncoding.Instance) (xs : List (Transcript I.queries))
    (v : Verdict) (h : xs ≠ [] ∨ v.previous.isSome = true) :
    ∃ b, (xs.foldl (advance I) v).previous = some b := by
  induction xs generalizing v with
  | nil =>
    rcases h with ne | h
    · exact False.elim (ne rfl)
    · exact Option.isSome_iff_exists.mp h
  | cons x xs ih => exact ih (advance I v x) (Or.inr rfl)

private theorem run_packed (I : ActualRankEncoding.Instance) (words : List (Transcript I.queries))
    (hne : words ≠ []) (h : 0 < I.queries ∨ words.length = 1) :
    let verdict := words.foldl (advance I) initial
    RunsIn (start I.queries (RankInstanceTM.instanceCode I) (encodeWords words))
      (final I.queries (RankInstanceTM.instanceCode I) (encodeWords words) verdict) (timeBound I words.length) := by
  let verdict := words.foldl (advance I) initial
  let p := RankInstanceTM.instanceCode I
  let bits := encodeWords words
  let frame : Stacks := { width := List.replicate I.queries () }
  have shape : 0 < I.queries ∨ words = [] ∨ ∃ x, words = [x] ∧ initial.previous = none := by
    rcases h with hp | h
    · exact Or.inl hp
    · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h
      exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
  have read := run_words I words initial [] shape
  obtain ⟨b, hb⟩ := final_output_exists I words initial (Or.inl hne)
  have endRun : RunsIn (ready .next verdict { frame with seen := bits.reverse } p)
      (ready .restoreWitness verdict { frame with seen := bits.reverse } p) 1 := by
    have e : verdict = ⟨verdict.okay, some b⟩ := by
      change verdict.previous = some b at hb
      rw [← hb]
    rw [e]
    exact one (end_rows { frame with seen := bits.reverse } _ b p)
  have restore := restore_run frame verdict p bits.reverse
  simp only [List.append_nil] at read
  have run := thenRun (thenRun read endRun) restore
  have time : words.length * (RankRowTM.timeBound I + 3 * I.queries + 5) + 1 + (bits.reverse.length + 1) =
      timeBound I words.length := by
    simp only [bits, timeBound, List.length_reverse, length_words]
    rw [show RankRowTM.timeBound I + 4 * I.queries + 5 =
      (RankRowTM.timeBound I + 3 * I.queries + 5) + I.queries by omega,
      Nat.mul_add words.length (RankRowTM.timeBound I + 3 * I.queries + 5)]
    omega
  simpa only [start, final, verdict, frame, time, List.reverse_reverse, List.append_nil, bits, p] using run

private def suffixTest {n : Nat} (out legal : Transcript n → Bool) (previous : Bool) :
    List (Transcript n) → Bool
  | [] => true
  | x :: xs => Bool.xor previous (out x) && legal x && suffixTest out legal (out x) xs

private theorem fold_some (I : ActualRankEncoding.Instance) (xs : List (Transcript I.queries))
    (ok previous : Bool) :
    (xs.foldl (advance I) ⟨ok, some previous⟩).okay =
      (ok && suffixTest I.outputCircuit.eval (ActualRankEncoding.certifiedBit I) previous xs) := by
  induction xs generalizing ok previous with
  | nil => simp [suffixTest]
  | cons x xs ih =>
    have h : advance I ⟨ok, some previous⟩ x =
        ⟨ok && ActualRankEncoding.certifiedBit I x && Bool.xor previous (I.outputCircuit.eval x),
          some (I.outputCircuit.eval x)⟩ := by
      simp [advance, firstCheck, addOutput, alternatesWith]
    rw [List.foldl_cons, h, ih]
    simp [suffixTest, Bool.and_assoc, Bool.and_left_comm]

private theorem suffix_ofFn {n k : Nat} (out legal : Transcript n → Bool) (v : Fin (k + 1) → Transcript n) :
    suffixTest out legal (out (v 0)) (List.ofFn fun i : Fin k => v i.succ) =
      ((List.finRange k).all (fun i => Bool.xor (out (v i.castSucc)) (out (v i.succ))) &&
        (List.finRange k).all (fun i => legal (v i.succ))) := by
  induction k with
  | zero => simp [suffixTest]
  | succ k ih =>
    rw [List.ofFn_succ, suffixTest]
    have ht := ih (fun i : Fin (k + 1) => v i.succ)
    rw [ht]
    simp [List.finRange_succ, List.all_map, Function.comp_def, Fin.castSucc_succ,
      Bool.and_assoc, Bool.and_left_comm]

private theorem fold_ofFn (I : ActualRankEncoding.Instance) {k : Nat} (v : Fin (k + 1) → Transcript I.queries) :
    ((List.ofFn v).foldl (advance I) initial).okay =
      rowTest I.outputCircuit.eval (ActualRankEncoding.certifiedBit I) v := by
  rw [List.ofFn_succ, List.foldl_cons]
  have h : advance I initial (v 0) =
      ⟨(List.ofFn (v 0)).all (!·) && ActualRankEncoding.certifiedBit I (v 0), some (I.outputCircuit.eval (v 0))⟩ := by
    simp [advance, initial, firstCheck, addOutput, alternatesWith]
  rw [h, fold_some, suffix_ofFn]
  unfold rowTest
  rw [List.ofFn_eq_map, List.all_map]
  conv_rhs => rw [List.finRange_succ (n := k)]
  simp [List.all_map, Function.comp_def, Bool.and_assoc, Bool.and_left_comm]

theorem encodeWords_ofFn {n rows : Nat} (v : Fin rows → Transcript n) :
    encodeWords (List.ofFn v) = ThresholdEncoding.encodeTable v := by
  unfold encodeWords ThresholdEncoding.encodeTable
  rw [List.flatMap_def, List.map_ofFn, List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have slot : finProdFinEquiv (i, j) = ⟨i.val * n + j.val, by
      have h := (finProdFinEquiv (i, j)).isLt
      simpa [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using h⟩ := by
    apply Fin.ext
    simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  rw [← slot, Equiv.symm_apply_apply]

theorem reencode_rows {rows n : Nat} (bits : List Bool) (h : bits.length = rows * n) :
    ThresholdEncoding.encodeTable (ThresholdEncoding.readTable (rows := rows) (columns := n) bits) = bits := by
  unfold ThresholdEncoding.encodeTable
  apply List.ext_getElem (by simp [h])
  intro i hi hb
  rw [List.getElem_ofFn]
  let slot : Fin (rows * n) := ⟨i, by omega⟩
  let ij := finProdFinEquiv.symm slot
  change ThresholdEncoding.readTable bits ij.1 ij.2 = bits[i]
  have slot_eq : finProdFinEquiv (ij.1, ij.2) = slot := finProdFinEquiv.apply_symm_apply slot
  unfold ThresholdEncoding.readTable
  rw [slot_eq, List.getD_eq_getElem?_getD]
  exact congrArg (fun v : Option Bool => v.getD false) (List.getElem?_eq_getElem hb)

/-- The streaming checks and the checks of chronological pairs together
give exactly the original certificate predicate. -/
theorem check_split {n k : Nat} (G : CertificateVerifier.Signs n) (out legal : Transcript n → Bool)
    (v : Fin (k + 1) → Transcript n) :
    CertificateVerifier.check G out legal v =
      (rowTest out legal v && (List.finRange (k + 1)).all fun i => (List.finRange (k + 1)).all fun j =>
        CertificateVerifier.implies (decide (i < j)) (CertificateVerifier.pairTest G (v i) (v j))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [CertificateVerifier.check, rowTest, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨zero, alternate⟩, each⟩
    exact ⟨⟨⟨zero, alternate⟩, fun i => (each i).1⟩, fun i => (each i).2⟩
  · rintro ⟨⟨⟨zero, alternate⟩, legalEach⟩, pairEach⟩
    exact ⟨⟨zero, alternate⟩, fun i => ⟨legalEach i, pairEach i⟩⟩

/-- The row scan returns the original width, witness, and program stacks
and clears the intermediate stacks for the next phase. -/
theorem run_raw_rows_final (I : ActualRankEncoding.Instance) (k : Nat) (bits : List Bool)
    (hk : k < 2 ^ I.queries) (hlen : bits.length = (k + 1) * I.queries) :
    ∃ v, Nonempty (EvalsToInTime machine.step
      (start I.queries (RankInstanceTM.instanceCode I) bits)
      (some (final I.queries (RankInstanceTM.instanceCode I) bits v)) (timeBound I (k + 1))) ∧
      v.okay = rowTest I.outputCircuit.eval (ActualRankEncoding.certifiedBit I) (k := k) (ThresholdEncoding.readTable bits) := by
  let v : Fin (k + 1) → Transcript I.queries := ThresholdEncoding.readTable bits
  let words := List.ofFn v
  have hne : words ≠ [] := by
    intro h
    have e := congrArg List.length h
    simp [words] at e
  have hwidth : 0 < I.queries ∨ words.length = 1 := by
    by_cases hq : I.queries = 0
    · have hz : k = 0 := by simp [hq] at hk; omega
      exact Or.inr (by simp [words, hz])
    · exact Or.inl (Nat.pos_of_ne_zero hq)
  have hbits : encodeWords words = bits := (encodeWords_ofFn v).trans (reencode_rows bits hlen)
  have run := run_packed I words hne hwidth
  dsimp only at run
  rw [hbits, show words.length = k + 1 from List.length_ofFn] at run
  exact ⟨_, run, fold_ofFn I v⟩

/-- After the range and length guard, check every certificate word and
compare each successive output. The caller receives the original bit
string and compiled token stream for the chronological pair checks. -/
theorem run_raw_rows (I : ActualRankEncoding.Instance) (k : Nat) (bits : List Bool)
    (hk : k < 2 ^ I.queries) (hlen : bits.length = (k + 1) * I.queries) :
    ∃ c, Nonempty (EvalsToInTime machine.step
      (start I.queries (RankInstanceTM.instanceCode I) bits) (some c) (timeBound I (k + 1))) ∧
      machine.step c = none ∧
      accepted c = rowTest I.outputCircuit.eval (ActualRankEncoding.certifiedBit I) (k := k)
        (ThresholdEncoding.readTable bits) ∧
      witnessTape c = bits ∧ programTape c = RankInstanceTM.instanceCode I := by
  obtain ⟨_, run, eq⟩ := run_raw_rows_final I k bits hk hlen
  exact ⟨_, run, rfl, eq, rfl, rfl⟩

/-- The entire pass has a single-exponential clock in the raw instance
length. The row count comes from the same range guard as the verifier. -/
theorem decoded_rows_clock {input : List Bool} {I : ActualRankEncoding.Instance}
    (hd : ActualRankEncoding.readInstance input = some I) {k : Nat} (hk : k < 2 ^ I.queries) :
    timeBound I (k + 1) ≤ 2 ^ (7 * input.length + 18) := by
  let L := input.length
  have hsize := ActualRankEncoding.readInstance_nodes hd
  have hq : I.queries ≤ L := by dsimp [L]; omega
  have hrows : k + 1 ≤ 2 ^ L := hk.trans_le (Nat.pow_le_pow_right (by decide) hq)
  have hL : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hp6 : (L + 1) ^ 6 ≤ 2 ^ (6 * L) := by
    rw [Nat.mul_comm 6 L, pow_mul]
    exact Nat.pow_le_pow_left hL _
  have hrow : RankRowTM.timeBound I ≤ 118098 * 2 ^ (6 * L) := by
    have hpoly := (RankRowTM.timeBound_quadratic I).trans
      (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left (RankInstanceTM.decoded_program_bound hd) 2))
    have hcoef : 18 * (81 * (L + 1) ^ 3) ^ 2 = 118098 * (L + 1) ^ 6 := by ring
    change RankRowTM.timeBound I ≤ 18 * (81 * (L + 1) ^ 3) ^ 2 at hpoly
    rw [hcoef] at hpoly
    exact hpoly.trans (Nat.mul_le_mul_left _ hp6)
  have hlinear : L + 1 ≤ 2 ^ (6 * L) := hL.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hcycle : RankRowTM.timeBound I + 4 * I.queries + 5 ≤ 2 ^ (6 * L + 17) := by
    rw [pow_add, show (2 : Nat) ^ 17 = 131072 by decide]
    omega
  have hmain := Nat.mul_le_mul hrows hcycle
  rw [← pow_add, show L + (6 * L + 17) = 7 * L + 17 by omega] at hmain
  have htwo : 2 ≤ 2 ^ (7 * L + 17) := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ 7 * L + 17 by omega)
  unfold timeBound
  change _ ≤ 2 ^ (7 * L + 18)
  rw [show 7 * L + 18 = (7 * L + 17) + 1 by omega, pow_succ]
  omega

end NPOracle.RankRowsTM
