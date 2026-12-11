import Theoretical.Machines.BitOracle.BitOracleReplayStep

namespace NPOracle.BitOracleReplayTM

open Turing StateTransition BitOracleTime BitOracleReplay

variable (M : Machine)

private theorem send_bit (c : M.base.Cfg) :
    (machine M true).step (playing M c []) =
      some (config M none c.var c.stk [] [] [] [report M c]) := by
  change TM2.step (instructions M true) _ = _
  simp [TM2.step,TM2.stepAux,instructions,config,playing,pop,clean,finish,bank,bit,report,
    drop_input,List.head?_map]
  funext k
  rcases k with (k|k) <;> first | rfl | cases k <;> rfl

private def dumping (r : M.base.σ) (w : Work M) (rev : List Bool) :=
  config M (some .dump) r w [] [] rev []

private def writing (r : M.base.σ) (w : Work M) (rev out : List Bool) :=
  config M (some .write) r w [] [] rev out

private theorem send_query (c : M.base.Cfg) :
    (machine M false).step (playing M c []) = some (dumping M c.var c.stk []) := by
  change TM2.step (instructions M false) _ = _
  simp [TM2.step,TM2.stepAux,instructions,config,playing,pop,clean,finish,bank,jump,dumping,drop_input]

private theorem set_query (w : Work M) (rev : List Bool) (xs : List (M.base.Γ M.queryStack)) :
    Function.update (bank M w [] [] rev []) (.inl M.queryStack) xs =
      bank M (Function.update w M.queryStack xs) [] [] rev [] := by
  funext k
  rcases k with (k|k)
  · by_cases e : k = M.queryStack
    · subst k; simp [bank]
    · simp [Function.update,bank,e]
  · cases k <;> rfl

private theorem dump_one (r : M.base.σ) (w : Work M) (rev : List Bool)
    (x : M.base.Γ M.queryStack) (xs : List (M.base.Γ M.queryStack)) (h : w M.queryStack = x::xs) :
    (machine M false).step (dumping M r w rev) =
      some (dumping M r (Function.update w M.queryStack xs) (M.queryAlphabet x :: rev)) := by
  change TM2.step (instructions M false) _ = _
  simp [TM2.step,TM2.stepAux,instructions,config,dumping,clean,bank,jump,bit,h,set_query]
  funext k
  rcases k with (k|k) <;> first | rfl | cases k <;> rfl

private theorem dump_run (r : M.base.σ) (w : Work M) (rev : List Bool)
    (xs : List (M.base.Γ M.queryStack)) (h : w M.queryStack = xs) :
    ∃ u, RunsIn M false (dumping M r w rev)
      (writing M r u ((xs.map M.queryAlphabet).reverse ++ rev) []) (xs.length + 1) := by
  induction xs generalizing w rev with
  | nil =>
    refine ⟨Function.update w M.queryStack [],one M false ?_⟩
    change TM2.step (instructions M false) _ = _
    simp [TM2.step,TM2.stepAux,instructions,config,dumping,clean,bank,jump,h,set_query,writing]
  | cons x xs ih =>
    obtain ⟨u,run⟩ := ih (Function.update w M.queryStack xs) (M.queryAlphabet x :: rev)
      (Function.update_self _ _ _)
    have full := follow M false (one M false (dump_one M r w rev x xs h)) run
    exact ⟨u,by simpa only [List.map_cons,List.length_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,Nat.add_comm 1 (xs.length + 1)] using full⟩

private theorem write_run (r : M.base.σ) (w : Work M) (rev out : List Bool) :
    RunsIn M false (writing M r w rev out)
      (config M none r w [] [] [] (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil =>
    apply one
    change TM2.step (instructions M false) _ = _
    simp [TM2.step,TM2.stepAux,instructions,writing,config,pop,clean,bank]
  | cons b tail ih =>
    have step : (machine M false).step (writing M r w (b::tail) out) = some (writing M r w tail (b::out)) := by
      change TM2.step (instructions M false) _ = _
      simp [TM2.step,TM2.stepAux,instructions,writing,config,pop,clean,jump,bank,bit,Function.update]
      funext k
      rcases k with (k|k) <;> first | rfl | cases k <;> rfl
    have full := follow M false (one M false step) (ih (b::out))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm 1 (tail.length+1)] using full

theorem run_result (mode : Bool) (c : M.base.Cfg) :
    ∃ d, RunsIn M mode (playing M c []) d (1 + 2 * ((c.stk M.queryStack).length + 1)) ∧
      d.l = none ∧ d.stk (.inr .output) = result M mode c := by
  cases mode with
  | true => exact ⟨_,widen M true (one M true (send_bit M c)) (by omega),rfl,rfl⟩
  | false =>
    obtain ⟨u,h⟩ := dump_run M c.var c.stk [] (c.stk M.queryStack) rfl
    rw [List.append_nil] at h
    have restore := write_run M c.var u (query M c).reverse []
    rw [List.reverse_reverse,List.append_nil,List.length_reverse,show (query M c).length =
      (c.stk M.queryStack).length from List.length_map _] at restore
    have run := follow M false (one M false (send_query M c)) (follow M false h restore)
    rw [two_mul]
    exact ⟨_,run,rfl,rfl⟩

end NPOracle.BitOracleReplayTM
