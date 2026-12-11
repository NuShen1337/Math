import Theoretical.Machines.Core.StackMicrostepRowModel
import Theoretical.Machines.Core.StackMicrostepWindow
import Theoretical.Machines.Core.StackMicrostepFinite
import Theoretical.Tiling.TilingTapeWindow

namespace NPOracle.StackMicrostep

open GridTiling.TapeWindow

variable {K Λ σ Choice : Type} {Γ : K → Type} {n : Nat}
variable [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice}

private theorem strip_window (f : Fin (n + 1) → RowCell program) (i : Fin (n + 1)) :
    columnWindow (atCell f i) = atCell (fun j => (f j).2) i := by
  apply Window.ext
  · by_cases h : 0 < i.val <;> simp [columnWindow, atCell, h]
  · rfl
  · by_cases h : i.val + 1 < n + 1 <;> simp [columnWindow, atCell, h]

theorem make_row_conforms (head : RowHeader program) (tapes : Stacks Γ) :
    Conforms (makeRow (n := n) head tapes) ⟨head.current.val, tapes⟩ :=
  fun _ => ⟨rfl, rfl⟩

variable [DecidableEq K]

theorem row_overlap {row : Row program n} (valid : RowValid row) : Consistent row :=
  ⟨valid.west.1, valid.east.1, fun i j h => ⟨(valid.adjacent i j h).1, (valid.adjacent i j h).2.1⟩⟩

theorem header_constant {row : Row program n} (valid : RowValid row) (i : Fin (n + 1)) :
    (row i).center.1 = (row 0).center.1 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact ((valid.adjacent i.castSucc i.succ rfl).2.2).symm.trans ih

private theorem strip_conforming_row {row : Row program n} {s : State Γ Λ σ}
    (valid : RowValid row) (repr : Conforms row s) (i : Fin (n + 1)) :
    columnWindow (row i) = atCell (stackColumns s.tapes) i := by
  have words := determined_by_centers row (row_overlap valid)
  have was (j : Fin (n + 1)) := (repr j).2
  conv_lhs => rw [words]
  rw [strip_window]
  congr 1
  exact funext was

theorem make_row_valid (head : RowHeader program) (tapes : Stacks Γ)
    (command : finitePlan program head.choice head.current (fun k => (tapes k).head?) =
      some (head.following, head.action))
    (space : fitsColumns tapes n) (after : fitsColumns (head.action.apply tapes) n) :
    RowValid (makeRow (n := n) head tapes) := by
  have windows := atCell_consistent (fun i : Fin (n + 1) => (head, stackColumns tapes i))
  refine ⟨⟨windows.first, ?_⟩, ⟨windows.last, (fits_east_iff head.action tapes space).mpr after⟩, ?_⟩
  · change finitePlan program head.choice head.current (stackColumns tapes (0 : Fin (n + 1))) = _
    rwa [first_column_heads]
  · intro i j next
    exact ⟨(windows.adjacent i j next).1, (windows.adjacent i j next).2, rfl⟩

theorem make_row_transition (head next : RowHeader program) (tapes : Stacks Γ)
    (space : fitsColumns tapes n) (current : head.following = next.current) (i : Fin (n + 1)) :
    vertical (makeRow head tapes i) (makeRow next (head.action.apply tapes) i).center := by
  refine ⟨current, ?_⟩
  change head.action.localWrite (columnWindow (atCell (fun (j : Fin (n + 1)) => (head, stackColumns tapes j)) i)) =
    stackColumns (head.action.apply tapes) i
  rw [strip_window]
  exact local_write_correct head.action tapes space i

/-- Each adjacent compatible row implements the genuine next machine
state. The right border forbids dropping live data on a push. -/
theorem row_transition_sound {before after : Row program n} {s : State Γ Λ σ}
    (valid : RowValid before) (repr : Conforms before s) (space : fitsColumns s.tapes n)
    (compatible : ∀ i, vertical (before i) (after i).center) :
    ∃ c t, transition program c s = some t ∧ fitsColumns t.tapes n ∧ Conforms after t := by
  let head := (before 0).center.1
  have localHeader (i : Fin (n + 1)) : (before i).center.1 = head := header_constant valid i
  have oldControl : head.current.val = s.control := (repr 0).1
  have oldHeads : (before 0).center.2 = fun k => (s.tapes k).head? :=
    (repr 0).2.trans (first_column_heads _)
  have command : plan program head.choice s.control (fun k => (s.tapes k).head?) =
      some (head.following.val, head.action) := by
    have h := valid.west.2
    change finitePlan program head.choice head.current (before 0).center.2 = _ at h
    rw [oldHeads] at h
    rw [← oldControl, ← finite_plan_correct, h]
    rfl
  have east : head.action.fitsEast (stackColumns s.tapes (Fin.last n)) := by
    have h := valid.east.2
    rwa [localHeader, (repr _).2] at h
  refine ⟨head.choice, ⟨head.following.val, head.action.apply s.tapes⟩, ?_,
    (fits_east_iff head.action s.tapes space).mp east, ?_⟩
  · simp only [transition, command, Option.map_some]
  · intro i
    have ctrl := (compatible i).1
    have symbols := (compatible i).2
    rw [localHeader] at ctrl symbols
    rw [strip_conforming_row valid repr, local_write_correct head.action s.tapes space] at symbols
    exact ⟨(congrArg Subtype.val ctrl).symm, symbols.symm⟩

end NPOracle.StackMicrostep
