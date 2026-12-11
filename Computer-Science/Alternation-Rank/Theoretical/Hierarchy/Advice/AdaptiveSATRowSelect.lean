import Theoretical.Hierarchy.Advice.AdaptiveSATRowSelectModel
import Theoretical.Machines.Core.FirstSetBitTM
import Theoretical.Machines.Core.FixedBlockSelectTM
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop

namespace NPOracle.AdaptiveSATRowSelect

open Turing StateTransition AdaptiveSATBlocks

theorem table_as_rows {m n : Nat} (table : Transcript (m * n)) :
    List.ofFn table = (List.ofFn fun i : Fin m => List.ofFn (readTable table i)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg table
  apply Fin.ext
  change i.val * n + j.val = j.val + n * i.val
  rw [Nat.mul_comm, Nat.add_comm]

theorem mask_index {n : Nat} (mask : Transcript n) :
    (List.ofFn mask).findIdx? id = (selected mask).map Fin.val := by
  rw [List.ofFn_eq_map, List.findIdx?_map, Function.id_comp, selected, List.find?_eq_bind_findIdx?_getElem?]
  cases h : (List.finRange n).findIdx? mask with
  | none => rfl
  | some j =>
    have hj := (List.findIdx?_eq_some_iff_getElem.mp h).choose
    rw [Option.bind_some, List.getElem?_eq_getElem hj, List.getElem_finRange]
    rfl

private abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩
private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩
private theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (bound : m ≤ n) : RunsIn a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans bound⟩⟩

private theorem mask_inj : Function.Injective maskPhase.slot := by intro a b h; cases a <;> cases b <;> first | rfl | cases h
private theorem select_inj : Function.Injective selectPhase.slot := fun _ _ => Sum.inr.inj

private noncomputable def saved (table : List Bool) (width : Nat) (c : FirstSetBitTM.Cfg) : Tapes :=
  StackPhaseLink.place maskPhase (source table width) c.stk

private theorem handoff (table : List Bool) (width index : Nat) (c : FirstSetBitTM.Cfg) (halt : c.l = none)
    (position : c.stk true = List.replicate index ()) :
    machine.step (StackPhaseLink.image maskPhase (source table width) c) =
      some (StackPhaseLink.image selectPhase (saved table width c) (FixedBlockSelectTM.start table width index)) := by
  let work := saved table width c
  have tapeEq : StackPhaseLink.place selectPhase work (FixedBlockSelectTM.start table width index).stk = work := by
    apply StackPhaseLink.place_agrees selectPhase select_inj
    · intro k
      by_cases h : k = .index
      · subst k
        have ix := StackPhaseLink.place_here maskPhase mask_inj (source table width) c.stk true
        exact ix.trans position
      · have outside : ¬ ∃ k' : Bool, maskPhase.slot k' = selectPhase.slot k := by
          rintro ⟨t, equal⟩
          cases t with
          | false => cases equal
          | true => exact h (Sum.inr.inj equal).symm
        have same := StackPhaseLink.place_other maskPhase (source table width) c.stk _ outside
        cases k <;> first | exact same | exact False.elim (h rfl)
    · exact fun _ _ => rfl
  unfold StackPhaseLink.image
  rw [halt, tapeEq]
  rfl

private theorem mask_result {n : Nat} (mask : Transcript (n + 1)) :
    let j := (selected mask).getD ⟨0, Nat.zero_lt_succ n⟩
    (FirstSetBitTM.final (List.ofFn mask)).l = none ∧
      (FirstSetBitTM.final (List.ofFn mask)).stk true = List.replicate j.val () := by
  simp only [FirstSetBitTM.final, mask_index]
  cases selected mask <;> exact ⟨rfl, rfl⟩

theorem select_table_row {m n : Nat} (table : Transcript (m * n)) (j : Fin m) :
    ∃ suffix, FixedBlockSelectTM.RunsIn (FixedBlockSelectTM.start (List.ofFn table) n j.val)
      (FixedBlockSelectTM.finish (List.ofFn (readTable table j)) suffix) (FixedBlockSelectTM.timeBound n j.val) := by
  let rows := List.ofFn fun i : Fin m => List.ofFn (readTable table i)
  let before := rows.take j.val
  let after := rows.drop (j.val + 1)
  have lt : j.val < rows.length := by simpa only [rows, List.length_ofFn] using j.isLt
  have cell : rows[j.val] = List.ofFn (readTable table j) := by simp [rows]
  have split : rows = before ++ List.ofFn (readTable table j) :: after := by
    have sep := List.take_append_drop j.val rows
    rw [List.drop_eq_getElem_cons lt, cell] at sep
    exact sep.symm
  have packed := congrArg List.flatten split
  have size : before.length = j.val := by simp [before, rows]
  have fixed : ∀ row ∈ before, row.length = n := by
    intro row mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ((List.take_sublist j.val rows).subset mem)
    exact List.length_ofFn
  have run := FixedBlockSelectTM.run_select n before (List.ofFn (readTable table j)) after.flatten fixed List.length_ofFn
  simp only [List.flatten_append, List.flatten_cons] at packed
  rw [List.append_assoc, ← packed, size] at run
  rw [table_as_rows]
  exact ⟨after.flatten, run⟩

/-- Read a mask and select its row in one finite machine. In particular,
the empty mask defaults to row zero, exactly as the H1 response decoder does. -/
theorem run_selected_row {m width : Nat} (mask : Transcript (m + 1)) (table : Transcript ((m + 1) * width)) :
    let j := (selected mask).getD ⟨0, Nat.zero_lt_succ m⟩
    ∃ c, Nonempty (EvalsToInTime machine.step (start (List.ofFn mask) (List.ofFn table) width) (some c)
      (timeBound (m + 1) width)) ∧ c.l = none ∧ c.stk (.inr .output) = List.ofFn (readTable table j) := by
  let j := (selected mask).getD ⟨0, Nat.zero_lt_succ m⟩
  let middle := FirstSetBitTM.final (List.ofFn mask)
  let raw := List.ofFn table
  let work := saved raw width middle
  have ⟨halt, pos⟩ := mask_result mask
  have maskRun := StackPhaseLink.embed_run maskPhase mask_inj (fun _ => rfl) (source raw width)
    FirstSetBitTM.instructions instructions (fun _ => rfl) (FirstSetBitTM.run_mask (List.ofFn mask))
  obtain ⟨suffix, choose⟩ := select_table_row table j
  let last := FixedBlockSelectTM.finish (List.ofFn (readTable table j)) suffix
  have selection := StackPhaseLink.embed_run selectPhase select_inj (fun _ => rfl) work
    FixedBlockSelectTM.instructions instructions (fun _ => rfl) choose
  let finish : Cfg := ⟨none, selectPhase.save last.var, StackPhaseLink.place selectPhase work last.stk⟩
  have close : machine.step (StackPhaseLink.image selectPhase work last) = some finish := by
    unfold StackPhaseLink.image
    rfl
  have run := follow (follow (follow maskRun (one (handoff raw width j.val middle halt pos))) selection) (one close)
  have bound : (j.val + 1) * (2 * width + 3) ≤ (m + 1) * (2 * width + 3) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
  refine ⟨finish, widen run ?_, rfl, ?_⟩
  · simp only [List.length_ofFn, timeBound, FixedBlockSelectTM.timeBound]
    omega
  · exact StackPhaseLink.place_here selectPhase select_inj work last.stk .output

end NPOracle.AdaptiveSATRowSelect
