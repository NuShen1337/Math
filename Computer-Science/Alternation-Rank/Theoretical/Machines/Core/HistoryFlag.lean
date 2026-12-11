import Theoretical.Hierarchy.Advice.BatchReplayProbe
import Theoretical.Machines.BitOracle.BitDigits
import Theoretical.Machines.BitOracle.BitWriterState

namespace NPOracle.BitOracleReplay.Batch

open Turing BitOracleTime BitEmit SATQueryCertificate

variable (M : Machine)

open BitOracleFinite (image bank phase Code)
open BitMachineCompose (init_at init_else)

private def flag : BitOracleFinite.Label M → Bool := Sum.elim (fun _ => false) M.calls

private def simulate (b : Bool) : BitOracleFinite.Label M → Code M
  | .inl _ => .goto fun _ => .inl true
  | .inr l => StackPhaseLink.code (phase M) (instruction M l b)

/-- The second register distinguishes a reply from the control bit.
Reset it before running translated source code, including a bare goto. -/
private noncomputable def probe : Machine :=
  let A := BitOracleFinite.machine M (fun _ => False) 0
  { A with
    base := { A.base with main := .inr M.base.main }
    calls := fun _ => true
    resume := fun l b => .branch Prod.snd
      (.load (fun r => (r.1,false)) (simulate M b l))
      (if b then .push none (fun _ => flag M l) .halt
       else .load (fun r => (r.1,true)) (.goto fun _ => l)) }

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

private theorem move (c : M.base.Cfg) (b : Bool) :
    advance (probe M) (advance (probe M) (image M c) false) b = image M (advance M c b) := by
  obtain ⟨l,v,w⟩ := c
  cases l with
  | none => rfl
  | some l =>
    have sim := StackPhaseLink.code_aux (phase M) (fun _ _ => Option.some.inj) (fun _ => rfl)
      (fun _ => []) (instruction M l b) v w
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

private def controls (w : List Bool) := w.flatMap fun b => [false,b]

private theorem simulate_all (w past : List Bool) :
    replay (probe M) w (controls past) = image M (replay M w past) := by
  induction past using List.reverseRecOn with
  | nil => exact start M w
  | append_singleton past b ih =>
    have eq : controls (past ++ [b]) = (controls past ++ [false]) ++ [b] := by
      simp [controls]
    rw [eq,replay_snoc,replay_snoc,replay_snoc,ih,move]

variable {X : Type} {s w past : X → List Bool}

private theorem controls_writer (hp : Writes s past) :
    Writes s (fun a => controls (past a)) := by
  let n := fun a => (past a).length
  have bits : Writes s (fun a => List.ofFn (past a).get) := hp.eq fun a => by simp
  have d := Tests.digit (f := fun z : Rows n => (past z.1).get)
    (bits.row n) (fun z => z.2) (Counts.column s n)
  have rows := Writes.rows hp.length (fun a i => [false,(past a).get i])
    ((Writes.fixed _ [false]).append d)
  refine rows.eq fun a => ?_
  have eq : (List.finRange (past a).length).map (past a).get = past a := by
    rw [← List.ofFn_eq_map]
    simp
  unfold controls
  conv => rhs; arg 2; rw [← eq]
  rw [List.flatMap_map]

theorem history_flag (hw : Writes s w) (hp : Writes s past) :
    Tests s (fun a => (M.queryAt (replay M (w a) (past a))).isSome) := by
  have h := result_writer (probe M) hw ((controls_writer hp).append (Writes.fixed _ [true])) true
  refine h.eq fun a => ?_
  rw [replay_snoc,simulate_all,BitOracleReplayTM.result,ite_eq_left rfl,observe]

end NPOracle.BitOracleReplay.Batch
