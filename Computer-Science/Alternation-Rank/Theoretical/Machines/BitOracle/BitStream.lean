import Theoretical.Machines.BitOracle.BitStreamModel
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.BitStream.Table

open Turing StateTransition Polynomial SATQueryCertificate

variable (T : Table) (rev : Bool)

private def state (l : Option Bool) (s : T.State) (src out : List Bool) : T.Cfg :=
  ⟨l, (s, none), fun k => if k then out else src⟩

private abbrev Runs (a b : T.Cfg) (n : Nat) :=
  Nonempty (EvalsToInTime (T.machine rev).step a (some b) n)

private theorem one {a b : T.Cfg} (h : (T.machine rev).step a = some b) : T.Runs rev a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : T.Cfg} {m n : Nat}
    (h : T.Runs rev a b m) (k : T.Runs rev b c n) : T.Runs rev a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (T.machine rev).step m n _ _ _ h k⟩

private theorem widen {a b : T.Cfg} {m n : Nat} (h : T.Runs rev a b m) (le : m ≤ n) :
    T.Runs rev a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

local macro "single" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, emit, reset, clear,
      state, Function.update] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem consume (s : T.State) (w out : List Bool) :
    T.Runs rev (T.state (some false) s w out)
      (T.state (if rev then none else some true) T.start [] ((T.scan s w).reverse ++ out)) (w.length + 1) := by
  induction w generalizing s out with
  | nil =>
    apply T.one
    rw [scan]
    cases rev <;> cases ht : T.stop s <;>
      simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, emit, reset, state, ht, Function.update] <;>
      congr 2 <;> funext k <;> cases k <;> rfl
  | cons b w ih =>
    obtain ⟨s', bit, he⟩ : ∃ s' bit, T.read s b = (s', bit) := ⟨_, _, rfl⟩
    have step : (T.machine rev).step (T.state (some false) s (b :: w) out) =
        some (T.state (some false) s' w (bit.toList ++ out)) := by
      cases bit <;>
        simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, emit, clear, state, he, Function.update]
        <;> congr 2 <;> funext k <;> cases k <;> rfl
    rw [scan, he, List.reverse_append, List.append_assoc, List.length_cons]
    have hrev : bit.toList.reverse = bit.toList := by cases bit <;> rfl
    rw [hrev]
    exact T.widen rev (T.follow rev (T.one rev step) (ih _ _)) (by omega)

private theorem restore (src out : List Bool) :
    T.Runs false (T.state (some true) T.start src out)
      (T.state none T.start (out.reverse ++ src) []) (out.length + 1) := by
  induction out generalizing src with
  | nil => apply T.one; single
  | cons b out ih =>
    have h : (T.machine false).step (T.state (some true) T.start src (b :: out)) =
        some (T.state (some true) T.start (b :: src) out) := by single
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact T.widen false (T.follow false (T.one false h) (ih _)) (by omega)

theorem scan_length (s : T.State) (w : List Bool) : (T.scan s w).length ≤ w.length + 1 := by
  induction w generalizing s with
  | nil => rw [scan]; cases T.stop s <;> simp
  | cons b w ih =>
    rw [scan, List.length_append, List.length_cons]
    have ht := ih (T.read s b).1
    cases (T.read s b).2 <;> simp only [Option.toList, List.length_cons, List.length_nil] <;> omega

theorem run (w : List Bool) :
    Nonempty (TM2OutputsInTime (T.machine rev) w (some (T.apply rev w)) (clock.eval w.length)) := by
  have hi : initList (T.machine rev) w = T.state (some false) T.start w [] := by
    refine congrArg (TM2.Cfg.mk _ (T.start, none)) ?_
    funext k
    cases k <;> rfl
  have run := T.consume rev T.start w []
  rw [List.append_nil, ← hi] at run
  have hout : haltList (T.machine rev) (T.apply rev w) =
      (if rev then T.state none T.start [] (T.scan T.start w).reverse
       else T.state none T.start (T.scan T.start w) []) := by
    cases rev <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      refine congrArg (TM2.Cfg.mk _ (T.start, none)) ?_ <;> funext k <;> cases k <;> rfl
  change T.Runs rev _ (haltList (T.machine rev) (T.apply rev w)) _
  rw [hout, clock, eval_add, eval_mul, eval_X, eval_ofNat, eval_ofNat]
  cases rev with
  | true => exact T.widen true run (by omega)
  | false =>
    have back := T.restore [] (T.scan T.start w).reverse
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at back
    exact T.widen false (T.follow false run back) (by have := T.scan_length T.start w; omega)

noncomputable def generator : Generator where
  machine := T.machine rev
  inputBool := rfl
  outputBool := rfl
  generate := T.apply rev
  clock := clock
  runs := T.run rev

end NPOracle.BitStream.Table
