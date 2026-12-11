import Theoretical.Machines.BitOracle.BitOracleFiniteTrace
import Theoretical.Machines.BitOracle.BitOracleReplayTM
import Theoretical.Machines.BitOracle.BitWriterState

namespace NPOracle.BitOracleReplay.Batch

open Turing BitOracleTime BitEmit SATQueryCertificate

variable (M : Machine)

open BitOracleFinite (image bank phase Code)
open BitMachineCompose (init_at init_else)

private def flag : BitOracleFinite.Label M → Bool := Sum.elim (fun _ => false) M.calls

private def simulate : BitOracleFinite.Label M → Code M
  | .inl _ => .goto fun _ => .inl true
  | .inr l => StackPhaseLink.code (phase M) (instruction M l false)

/-- With a false control bit the probe advances one step of the all-NO
run. A final true bit reads the call flag without advancing the source. -/
private noncomputable def probe : Machine :=
  let A := BitOracleFinite.machine M (fun _ => False) 0
  { A with
    base := { A.base with main := .inr M.base.main }
    calls := fun _ => true
    resume := fun l b => if b then .push none (fun _ => flag M l) .halt else simulate M l }

private theorem start (input : List Bool) :
    initial (probe M) input = image M (initial M input) := by
  refine congrArg (TM2.Cfg.mk _ (M.base.initialState,false)) ?_
  funext k
  change BitOracleFinite.Stack M at k
  cases k with
  | none => rfl
  | some k =>
    by_cases h : k = M.base.k₀
    · subst k
      exact (init_at (probe M).base _).trans (init_at M.base _).symm
    · have ne : some k ≠ (probe M).base.k₀ := fun eq => h (Option.some.inj eq)
      exact (init_else (probe M).base _ ne).trans (init_else M.base _ h).symm

private theorem placed (w : ∀ k, List (M.base.Γ k)) :
    StackPhaseLink.place (phase M) (fun _ => []) w = bank M w := by
  apply StackPhaseLink.place_agrees _ (fun _ _ => Option.some.inj)
  · exact fun _ => rfl
  · rintro (_|k) outside
    · rfl
    · exact False.elim (outside ⟨k,rfl⟩)

private theorem move (c : M.base.Cfg) :
    advance (probe M) (image M c) false = image M (advance M c false) := by
  obtain ⟨l,v,w⟩ := c
  cases l with
  | none => rfl
  | some l =>
    have sim := StackPhaseLink.code_aux (phase M) (fun _ _ => Option.some.inj) (fun _ => rfl)
      (fun _ => []) (instruction M l false) v w
    unfold StackPhaseLink.image at sim
    rw [placed,placed] at sim
    exact sim

private theorem observe (c : M.base.Cfg) :
    report (probe M) (advance (probe M) (image M c) true) = (M.queryAt c).isSome := by
  obtain ⟨l,v,w⟩ := c
  change (List.map (Equiv.refl Bool) ((Function.update (bank M w) none
    [flag M (l.elim (.inl true) .inr)]) none)).head?.getD false = _
  rw [Function.update_self]
  cases l with
  | none => rfl
  | some l => simp [flag,Machine.queryAt]; cases M.calls l <;> rfl

theorem replay_snoc (input past : List Bool) (b : Bool) :
    replay M input (past ++ [b]) = advance M (replay M input past) b := by
  simp [replay]

private theorem simulate_all (w : List Bool) (n : Nat) :
    replay (probe M) w (List.replicate n false) = image M (replay M w (List.replicate n false)) := by
  induction n with
  | zero => exact start M w
  | succ n ih =>
    rw [List.replicate_succ',replay_snoc,replay_snoc,ih,move]

variable {X : Type} {s w past : X → List Bool} {n : X → Nat}

theorem result_writer (hw : Writes s w) (hp : Writes s past) (decision : Bool) :
    Writes s (fun a => BitOracleReplayTM.result M decision (replay M (w a) (past a))) :=
  ((hw.pair hp).map (g := (BitOracleReplayTM.generator M decision).generate) ⟨_,rfl⟩).eq
    (fun _ => BitOracleReplayTM.generate M decision _ _)

theorem false_writer (hn : Counts s n) :
    Writes s (fun a => List.replicate (n a) false) := by
  refine (Writes.rows hn (fun _ _ => [false]) (Writes.fixed _ [false])).eq fun a => ?_
  have h (xs : List (Fin (n a))) : xs.flatMap (fun _ => [false]) = List.replicate xs.length false := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [ih,List.replicate_succ]
  rw [h,List.length_finRange]

theorem flag_writer (hw : Writes s w) (hn : Counts s n) :
    Tests s (fun a => (M.queryAt (replay M (w a) (List.replicate (n a) false))).isSome) := by
  have h := result_writer (probe M) hw ((false_writer hn).append (Writes.fixed _ [true])) true
  refine h.eq fun a => ?_
  rw [replay_snoc,simulate_all,BitOracleReplayTM.result,ite_eq_left rfl,observe]

end NPOracle.BitOracleReplay.Batch
