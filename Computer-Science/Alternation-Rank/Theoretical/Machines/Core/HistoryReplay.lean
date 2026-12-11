import Theoretical.Machines.Core.HistoryReplayModel
import Theoretical.Machines.BitOracle.BitOracleReplay

namespace NPOracle.BitOracleReplay

open Turing StateTransition BitOracleTime

variable (M : Machine) (O : List Bool → Prop)

private def Correct (c : M.base.Cfg) (bs : List Bool) :=
  ∀ pre b tail, bs = pre ++ b :: tail →
    let d := pre.foldl (advance M) c
    b = true ↔ (M.queryAt d).isSome = true ∧ O (query M d)

theorem guarded_bit (input : List Bool) (n : Nat) (pre : List Bool) (b : Bool) (tail : List Bool)
    (eq : replies M O input n = pre ++ b :: tail) :
    b = true ↔ (M.queryAt (replay M input pre)).isSome = true ∧
      O (query M (replay M input pre)) := by
  let v := run (guarded M O input n)
  change List.ofFn v = _ at eq
  have len := congrArg List.length eq
  simp only [List.length_ofFn,List.length_append,List.length_cons] at len
  let i : Fin n := ⟨pre.length,by omega⟩
  have bit : v i = b := by
    have h := congrArg (fun l : List Bool => l[pre.length]?) eq
    simp [show pre.length < n by omega] at h
    exact h
  have h : v i = true ↔ guarded M O input n i (history v i) := run_spec _ i
  unfold guarded at h
  rw [AdaptiveSATBlocks.history_word,eq,show i.val = pre.length from rfl,List.take_left,bit] at h
  exact h

theorem guarded_no (input : List Bool) (n : Nat) (pre : List Bool) (b : Bool) (tail : List Bool)
    (eq : replies M O input n = pre ++ b :: tail) (no : M.queryAt (replay M input pre) = none) :
    b = false := by
  have h := guarded_bit M O input n pre b tail eq
  simpa [no] using h

private theorem stop {c : M.base.Cfg} (halt : c.l = none) (bs : List Bool) :
    bs.foldl (advance M) c = c ∧ callsFrom M c bs = [] := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => simpa [callsFrom,Machine.queryAt,advance,halt] using ih

private theorem simulate {c d : M.base.Cfg} {k : Nat} {qs : List (List Bool)}
    (log : Trace (M.step (characteristic O)) M.queryAt c d k qs)
    (bs : List Bool) (bound : k ≤ bs.length) (ok : Correct M O c bs)
    (finish : k = bs.length ∨ d.l = none) :
    bs.foldl (advance M) c = d ∧ callsFrom M c bs = qs := by
  induction log generalizing bs with
  | refl c =>
    rcases finish with h | h
    · have e := List.length_eq_zero_iff.mp h.symm
      subst bs
      exact ⟨rfl,rfl⟩
    · exact stop M h bs
  | @next c d f k qs step _ ih =>
    cases bs with
    | nil => simp at bound
    | cons b bs =>
      have reply := ok [] b bs rfl
      dsimp only [List.foldl_nil] at reply
      have move : advance M c b = d := by
        obtain ⟨l,r,t⟩ := c
        cases l with
        | none => cases step
        | some l =>
          cases e : M.calls l with
          | false =>
            simp [Machine.step,advance,instruction,FinTM2.step,TM2.step,e] at step ⊢
            exact Option.some.inj step
          | true =>
            have val : b = characteristic O (query M ⟨some l,r,t⟩) := by
              apply Bool.eq_iff_iff.mpr
              simpa [Machine.queryAt,e,characteristic] using reply
            rw [val]
            simp [Machine.step,advance,instruction,query,e] at step ⊢
            exact Option.some.inj step
      have tail : Correct M O d bs := by
        intro p a t he
        rw [← move]
        exact ok (b :: p) a t (by simp [he])
      obtain ⟨h,g⟩ := ih bs (Nat.le_of_succ_le_succ bound) tail
        (finish.imp_left Nat.succ.inj)
      simp only [List.foldl_cons,callsFrom,move,h,g,and_self]

theorem guarded_trace (input : List Bool) (n : Nat) {c : M.base.Cfg} {k : Nat}
    {qs : List (List Bool)}
    (log : Trace (M.step (characteristic O)) M.queryAt (initial M input) c k qs)
    (bound : k ≤ n) (finish : k = n ∨ c.l = none) :
    replay M input (replies M O input n) = c ∧ actualCalls M O input n = qs := by
  have len : (replies M O input n).length = n := List.length_ofFn
  exact simulate M O log _ (len.symm ▸ bound : k ≤ (replies M O input n).length)
    (guarded_bit M O input n) (finish.imp_left fun e => e.trans len.symm)

theorem guarded_run (input : List Bool) (n : Nat) (c : M.base.Cfg)
    (ran : Nonempty (EvalsToInTime (M.step (characteristic O)) (initial M input) (some c) n))
    (halt : c.l = none) :
    replay M input (replies M O input n) = c := by
  obtain ⟨_,_,bound,log⟩ := TraceWithin.of_run M.queryAt ran
  exact (guarded_trace M O input n log bound (.inr halt)).1

theorem guarded_within (input : List Bool) (n : Nat) {c : M.base.Cfg} {qs : List (List Bool)}
    (log : TraceWithin (M.step (characteristic O)) M.queryAt (initial M input) c n qs)
    (halt : c.l = none) :
    replay M input (replies M O input n) = c ∧ actualCalls M O input n = qs := by
  obtain ⟨_,bound,tr⟩ := log
  exact guarded_trace M O input n tr bound (.inr halt)

theorem guarded_after_halt (input : List Bool) (n : Nat) (pre : List Bool) (b : Bool)
    (tail : List Bool) (eq : replies M O input n = pre ++ b :: tail)
    (halt : (replay M input pre).l = none) : b = false :=
  guarded_no M O input n pre b tail eq (by simp [Machine.queryAt,halt])

end NPOracle.BitOracleReplay
