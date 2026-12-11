import Theoretical.Tiling.TilingMachineTableauModel
import Theoretical.Tiling.TilingMachineStep

namespace NPOracle.GridTiling.TapeMachine

open TapeWindow (atCell)

variable {Q S : Type} {n time : Nat}

/-- Decode all rows and recover the time-ordered run. The center of each
local window contains the tape symbol and the selected head instruction. -/
theorem tableau_extract (allowed : Transition Q S) (tiles : Tiles Q S time n)
    (valid : MachineTableau allowed tiles) :
    ∃ (configs : Fin (time + 1) → Config Q S n) (actions : Fin (time + 1) → Instruction Q S),
      Run allowed configs ∧
      tiles = fun t => atCell ((configs t).annotated (actions t)) := by
  choose configs actions centers using fun t => single_head_annotated _ (valid.heads t)
  have rows (t : Fin (time + 1)) : tiles t = atCell ((configs t).annotated (actions t)) :=
    (TapeWindow.determined_by_centers _ (valid.windows.row t)).trans (congrArg atCell (centers t))
  refine ⟨configs, actions, ?_, funext rows⟩
  intro t u adjacent
  apply (step_iff_rows allowed (configs t) (configs u) (actions u)).mpr
  refine ⟨actions t, fun i => ?_⟩
  have cellRule := valid.windows.transition t u adjacent i
  change rowRule allowed (tiles t i) (centerRow tiles u i) at cellRule
  simpa only [rows t, centers u] using cellRule

private noncomputable def actionAt (allowed : Transition Q S)
    (configs : Fin (time + 1) → Config Q S n) (run : Run allowed configs) (t : Fin (time + 1)) :
    Instruction Q S :=
  if h : t.val + 1 < time + 1 then (run t ⟨t.val + 1, h⟩ rfl).choose
  else ⟨(configs t).tape (configs t).head, (configs t).control, .stay⟩

private theorem actionAt_step (allowed : Transition Q S)
    (configs : Fin (time + 1) → Config Q S n) (run : Run allowed configs)
    (t u : Fin (time + 1)) (adjacent : t.val + 1 = u.val) :
    let action := actionAt allowed configs run t
    let c := configs t
    let d := configs u
    allowed c.control (c.tape c.head) action ∧ moves action.direction c.head d.head ∧
      c.advance action d.head = d := by
  have fits : t.val + 1 < time + 1 := adjacent ▸ u.isLt
  have next : (⟨t.val + 1, fits⟩ : Fin (time + 1)) = u := Fin.ext adjacent
  have legal := (run t ⟨t.val + 1, fits⟩ rfl).choose_spec
  simp only [actionAt, dite_eq_left fits]
  simpa only [next] using legal

/-- Give each row the instruction witnessing the next step. The terminal
row has no outgoing local rule and its instruction can be chosen freely. -/
theorem tableau_of_run (allowed : Transition Q S)
    (configs : Fin (time + 1) → Config Q S n) (run : Run allowed configs) :
    ∃ actions : Fin (time + 1) → Instruction Q S,
      MachineTableau allowed (fun t => atCell ((configs t).annotated (actions t))) := by
  refine ⟨actionAt allowed configs run, ⟨⟨fun t => TapeWindow.atCell_consistent _, ?_⟩, ?_⟩⟩
  · intro t u adjacent i
    obtain ⟨legal, shifts, arrived⟩ := actionAt_step allowed configs run t u adjacent
    exact rows_of_instruction allowed (configs t) (configs u) _ _ legal shifts arrived i
  · intro t
    exact annotated_single_head _ _

/-- Finite rectangular window tilings with fixed endpoint rows are
equivalent to bounded nondeterministic machine runs with those endpoints. -/
theorem tableau_between_iff (allowed : Transition Q S) (first last : Config Q S n) :
    (∃ tiles : Tiles Q S time n, TableauBetween allowed first last tiles) ↔
    ∃ configs : Fin (time + 1) → Config Q S n,
      Run allowed configs ∧ configs 0 = first ∧ configs (Fin.last time) = last := by
  constructor
  · rintro ⟨tiles, valid, atFirst, atLast⟩
    obtain ⟨configs, actions, run, rfl⟩ := tableau_extract allowed tiles valid
    refine ⟨configs, run, projected_injective (funext fun i => ?_),
      projected_injective (funext fun i => ?_)⟩
    · exact (project_annotated _ _ i).symm.trans (congrFun atFirst i)
    · exact (project_annotated _ _ i).symm.trans (congrFun atLast i)
  · rintro ⟨configs, run, atFirst, atLast⟩
    obtain ⟨actions, valid⟩ := tableau_of_run allowed configs run
    refine ⟨fun t => atCell ((configs t).annotated (actions t)), valid,
      funext fun i => ?_, funext fun i => ?_⟩
    · exact (project_annotated _ _ i).trans (congrArg (fun c => Config.projected c i) atFirst)
    · exact (project_annotated _ _ i).trans (congrArg (fun c => Config.projected c i) atLast)

end NPOracle.GridTiling.TapeMachine
