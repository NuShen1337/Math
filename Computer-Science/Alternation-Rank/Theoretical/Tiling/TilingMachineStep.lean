import Theoretical.Tiling.TilingMachineStepModel
import Theoretical.Tiling.TilingTapeRow
import Theoretical.Tiling.TilingTapeWindow

namespace NPOracle.GridTiling.TapeMachine

open TapeRow (HeadPosition headPosition)
open TapeWindow (Window atCell)

variable {Q S : Type} {n : Nat}

private theorem annotated_head (c : Config Q S n) (action : Instruction Q S) (i : Fin (n + 1)) :
    headInfo (c.annotated action i).2 =
      if i = c.head then some (c.control, action) else none := by
  by_cases eq : i = c.head
  · subst i
    simp [Config.annotated, headPosition, headInfo]
  · by_cases lt : i < c.head <;> simp [Config.annotated, headPosition, headInfo, eq, lt]

theorem project_annotated (c : Config Q S n) (action : Instruction Q S) (i : Fin (n + 1)) :
    project (c.annotated action i) = c.projected i := by
  simp only [project, annotated_head, Config.projected]
  split <;> rfl

private theorem arrival_annotated (c : Config Q S n) (action : Instruction Q S) (dir : Direction)
    (i : Fin (n + 1)) :
    arrival dir (c.annotated action i) =
      if i = c.head ∧ action.direction = dir then some action.control else none := by
  unfold arrival
  rw [annotated_head]
  by_cases eq : i = c.head <;> simp [eq]

private theorem from_left (c : Config Q S n) (action : Instruction Q S) (i : Fin (n + 1)) :
    (atCell (c.annotated action) i).left.bind (arrival .right) =
      if c.head.val + 1 = i.val ∧ action.direction = .right then some action.control else none := by
  by_cases inside : 0 < i.val
  · let left : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have same : left = c.head ↔ c.head.val + 1 = i.val := by
      rw [Fin.ext_iff]
      dsimp [left]
      omega
    simp only [atCell, dite_eq_left inside, Option.bind_some]
    change arrival .right (c.annotated action left) = _
    rw [arrival_annotated]
    simp only [same]
  · have no : c.head.val + 1 ≠ i.val := by omega
    simp [atCell, inside, no]

private theorem from_right (c : Config Q S n) (action : Instruction Q S) (i : Fin (n + 1)) :
    (atCell (c.annotated action) i).right.bind (arrival .left) =
      if i.val + 1 = c.head.val ∧ action.direction = .left then some action.control else none := by
  by_cases inside : i.val + 1 < n + 1
  · let right : Fin (n + 1) := ⟨i.val + 1, inside⟩
    have same : right = c.head ↔ i.val + 1 = c.head.val := by
      rw [Fin.ext_iff]
    simp only [atCell, dite_eq_left inside, Option.bind_some]
    change arrival .left (c.annotated action right) = _
    rw [arrival_annotated]
    simp only [same]
  · have fits := c.head.isLt
    have no : i.val + 1 ≠ c.head.val := by omega
    simp [atCell, inside, no]

private theorem fits_iff_move (c : Config Q S n) (action : Instruction Q S) :
    fitsWindow (atCell (c.annotated action) c.head) action.direction ↔
      ∃ next, moves action.direction c.head next := by
  cases action.direction with
  | left =>
      by_cases inside : 0 < c.head.val
      · have witness : ∃ next : Fin (n + 1), next.val + 1 = c.head.val :=
          ⟨⟨c.head.val - 1, by have := c.head.isLt; omega⟩, by change c.head.val - 1 + 1 = c.head.val; omega⟩
        simp [fitsWindow, moves, atCell, inside, witness]
      · have no : ¬∃ next : Fin (n + 1), next.val + 1 = c.head.val := by
          rintro ⟨next, shift⟩
          omega
        simp [fitsWindow, moves, atCell, inside, no]
  | stay => simp [fitsWindow, moves]
  | right =>
      by_cases inside : c.head.val + 1 < n + 1
      · have witness : ∃ next : Fin (n + 1), c.head.val + 1 = next.val :=
          ⟨⟨_, inside⟩, rfl⟩
        simp [fitsWindow, moves, atCell, inside, witness]
      · have no : ¬∃ next : Fin (n + 1), c.head.val + 1 = next.val := by
          rintro ⟨next, shift⟩
          have fits := next.isLt
          omega
        simp [fitsWindow, moves, atCell, inside, no]

private theorem stays_here (c : Config Q S n) (action : Instruction Q S)
    (next : Fin (n + 1)) (shift : moves action.direction c.head next) :
    action.direction = .stay ↔ c.head = next := by
  cases dir : action.direction <;> simp only [dir, moves] at shift
  · have ne : c.head ≠ next := by
      intro eq
      rw [eq] at shift
      omega
    simp [ne]
  · simp [shift]
  · have ne : c.head ≠ next := by
      intro eq
      rw [eq] at shift
      omega
    simp [ne]

/-- Reading the three local cells reconstructs the global write and move
for a legal chosen direction. -/
theorem emit_advance (c : Config Q S n) (action : Instruction Q S)
    (next : Fin (n + 1)) (shift : moves action.direction c.head next) (i : Fin (n + 1)) :
    emit (atCell (c.annotated action) i) = (c.advance action next).projected i := by
  have center : (atCell (c.annotated action) i).center = c.annotated action i := rfl
  unfold emit
  rw [center, annotated_head]
  by_cases eq : i = c.head
  · subst i
    by_cases stay : action.direction = .stay
    · have same := (stays_here c action next shift).mp stay
      simp [stay, same, Config.projected, Config.advance]
    · have unequal := mt (stays_here c action next shift).mpr stay
      simp [stay, unequal, Config.projected, Config.advance]
  · simp only [eq, ite_false]
    rw [from_left, from_right]
    cases dir : action.direction
    · have shift' : next.val + 1 = c.head.val := by simpa [moves, dir] using shift
      have same : i.val + 1 = c.head.val ↔ i = next := by rw [Fin.ext_iff]; omega
      simp [same, Config.annotated, Config.projected, Config.advance, eq]
      rfl
    · have same : c.head = next := by simpa [moves, dir] using shift
      simp [Config.annotated, Config.projected, Config.advance, eq, ← same]
    · have shift' : c.head.val + 1 = next.val := by simpa [moves, dir] using shift
      have same : c.head.val + 1 = i.val ↔ i = next := by rw [Fin.ext_iff]; omega
      simp [same, Config.annotated, Config.projected, Config.advance, eq]
      rfl

theorem projected_injective : Function.Injective (Config.projected : Config Q S n → _) := by
  intro c d same
  have hTape : c.tape = d.tape :=
    funext (fun i => congrArg Prod.fst (congrFun same i))
  have cells := congrArg Prod.snd (congrFun same c.head)
  have hHead : c.head = d.head := by
    by_contra unequal
    simp [Config.projected, unequal] at cells
  have hControl : c.control = d.control := by simpa [Config.projected, hHead] using cells
  cases c
  cases d
  simp_all

theorem annotated_single_head (c : Config Q S n) (action : Instruction Q S) :
    singleHead (c.annotated action) :=
  TapeRow.headPosition_wellFormed c.head (c.control, action)

theorem single_head_annotated (row : Fin (n + 1) → Cell Q S) (ok : singleHead row) :
    ∃ (c : Config Q S n) (action : Instruction Q S), row = c.annotated action := by
  obtain ⟨head, ⟨q, action⟩, positions⟩ := TapeRow.wellFormed_shape _ ok
  refine ⟨⟨fun i => (row i).1, q, head⟩, action, funext ?_⟩
  intro i
  exact Prod.ext rfl (congrFun positions i)

private theorem legal_of_instruction (allowed : Transition Q S) (c : Config Q S n)
    (action : Instruction Q S) (legal : allowed c.control (c.tape c.head) action)
    (next : Fin (n + 1)) (shift : moves action.direction c.head next) (i : Fin (n + 1)) :
    legalWindow allowed (atCell (c.annotated action) i) := by
  intro q cmd current
  change headInfo (c.annotated action i).2 = some (q, cmd) at current
  rw [annotated_head] at current
  split at current
  · next eq =>
    subst i
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj current)
    exact ⟨legal, (fits_iff_move c action).mpr ⟨next, shift⟩⟩
  · contradiction

theorem rows_of_instruction (allowed : Transition Q S) (c d : Config Q S n)
    (action nextAction : Instruction Q S) (legal : allowed c.control (c.tape c.head) action)
    (shift : moves action.direction c.head d.head) (reached : c.advance action d.head = d)
    (i : Fin (n + 1)) :
    rowRule allowed (atCell (c.annotated action) i) (d.annotated nextAction i) := by
  refine ⟨legal_of_instruction allowed c action legal d.head shift i, ?_⟩
  rw [emit_advance c action d.head shift i, reached, project_annotated]

/-- One annotated row transition is equivalent to one nondeterministic
write-and-move step on the finite tape. The instruction decorating the
next head is free until the next step. -/
theorem step_iff_rows (allowed : Transition Q S) (c d : Config Q S n) (nextAction : Instruction Q S) :
    step allowed c d ↔ ∃ action, ∀ i,
      rowRule allowed (atCell (c.annotated action) i) (d.annotated nextAction i) := by
  constructor
  · rintro ⟨action, legal, shift, reached⟩
    exact ⟨action, rows_of_instruction allowed c d action nextAction legal shift reached⟩
  · rintro ⟨action, localStep⟩
    have self : headInfo (atCell (c.annotated action) c.head).center.2 = some (c.control, action) := by
      change headInfo (c.annotated action c.head).2 = _
      simp [annotated_head]
    obtain ⟨legal, fit⟩ := (localStep c.head).1 c.control action self
    obtain ⟨next, shift⟩ := (fits_iff_move c action).mp fit
    have finish : c.advance action next = d := projected_injective (funext fun i =>
      (emit_advance c action next shift i).symm.trans ((localStep i).2.trans (project_annotated d nextAction i)))
    have heads : next = d.head := congrArg Config.head finish
    subst next
    exact ⟨action, legal, shift, finish⟩

end NPOracle.GridTiling.TapeMachine
