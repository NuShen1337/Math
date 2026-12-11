import Theoretical.Hierarchy.Advice.BatchReplayLog

namespace NPOracle.BitOracleReplay.Batch

open Turing BitOracleTime BitEmit SATQueryCertificate

variable (M : Machine)

def streamAnswers (w : List Bool) (O : List Bool → Bool) : Nat → List Bool
  | 0 => []
  | i+1 =>
      let xs := streamAnswers w O i
      xs ++ [O (query M (replay M w xs))]

theorem stream_length (w : List Bool) (O : List Bool → Bool) (i : Nat) :
    (streamAnswers M w O i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [streamAnswers,ih]

def atTime (w : List Bool) (O : List Bool → Bool) (i : Nat) :=
  replay M w (streamAnswers M w O i)

theorem atTime_succ (w : List Bool) (O : List Bool → Bool) (i : Nat) :
    atTime M w O (i+1) = advance M (atTime M w O i) (O (query M (atTime M w O i))) := by
  unfold atTime
  rw [streamAnswers,replay_snoc]

theorem reaches {w : List Bool} {O : List Bool → Bool} {c d : M.base.Cfg}
    {n : Nat} {qs : List (List Bool)}
    (path : Trace (M.step O) M.queryAt c d n qs) (stop : d.l = none)
    {k i : Nat} (time : n + i ≤ k) (entry : atTime M w O i = c) :
    atTime M w O k = d := by
  induction path generalizing i with
  | refl c =>
    have le : i ≤ k := by omega
    clear time
    induction k,le using Nat.le_induction with
    | base => exact entry
    | succ j _ ih =>
      rw [atTime_succ,ih]
      simp [advance,stop]
  | @next a b c n qs step _ ih =>
    refine ih stop (i := i+1) (by omega) ?_
    rw [atTime_succ,entry]
    obtain ⟨l,v,u⟩ := a
    cases l with
    | none => cases step
    | some l =>
      cases e : M.calls l <;>
        simp [Machine.step,advance,instruction,query,FinTM2.step,TM2.step,e] at step ⊢ <;>
        exact Option.some.inj step

variable {X : Type} {s w : X → List Bool} {k : X → Nat}

/-- A deterministic bit generator can replay the answer computation
when its table supplies a uniformly readable oracle. -/
theorem finish_writer (hw : Writes s w) (hk : Counts s k)
    (O : X → List Bool → Bool) (b : X → Bool)
    (read : ∀ (u q : Rows k → List Bool), Writes u (fun z => s z.1) → Writes u q →
      Tests u (fun z => O z.1 (q z)))
    (runs : ∀ a, ∃ c qs, TraceWithin (M.step (O a)) M.queryAt
      (initial M (w a)) c (k a) qs ∧ c.l = none ∧ report M c = b a) :
    Tests s b := by
  have hist : Writes s (fun a => streamAnswers M (w a) (O a) (k a)) := by
    refine Writes.boundedSteps hk hk (fun a => streamAnswers M (w a) (O a))
      (Writes.fixed _ []) ?_ (fun a i le => (stream_length M _ _ _).le.trans le)
    intro u src _ old
    let q := fun z : Rows k => query M (atTime M (w z.1) (O z.1) z.2.val)
    have wr : Writes u q := result_writer M (hw.pull Sigma.fst src) old false
    exact old.append (read u q src wr)
  refine (result_writer M hw hist true).eq fun a => ?_
  obtain ⟨c,qs,⟨n,le,path⟩,stop,out⟩ := runs a
  have endState := reaches M (w := w a) path stop (k := k a) (i := 0) le rfl
  change [report M (atTime M (w a) (O a) (k a))] = [b a]
  rw [endState,out]

end NPOracle.BitOracleReplay.Batch
