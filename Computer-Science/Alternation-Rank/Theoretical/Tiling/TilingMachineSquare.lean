import Theoretical.Tiling.TilingMachineSquareModel
import Theoretical.Tiling.TilingMachineTableau
import Theoretical.Tiling.TilingBoundaryInterior

namespace NPOracle.GridTiling.TapeMachine

open TapeWindow (Window)

variable {Q S : Type} [DecidableEq Q] [DecidableEq S] {n : Nat}

private theorem vertical_iff (allowed : Q → S → Instruction Q S → Bool) (initial accepting : CellTest Q S)
    (a b : Window (Cell Q S)) :
    (boundaryRules allowed initial accepting).vertical a b = true ↔
      rowRule (fun q s step => allowed q s step = true) a b.center := by
  simp only [boundaryRules, rowRule, Bool.and_eq_true, decide_eq_true_eq]
  unfold legalWindow
  cases info : headInfo a.center.2 with
  | none => simp
  | some state =>
    obtain ⟨q, action⟩ := state
    cases dir : action.direction <;> simp [fitsWindow, dir]

private theorem squareCell_next (i j : Fin (n + 1)) :
    (squareCell n i).val.val + 1 = (squareCell n j).val.val ↔ i.val + 1 = j.val := by
  change i.val + 1 + 1 = j.val + 1 ↔ _
  omega

private theorem squareCell_first (i : Fin (n + 1)) : (squareCell n i).val.val = 1 ↔ i = 0 := by
  rw [Fin.ext_iff]
  change i.val + 1 = 1 ↔ i.val = 0
  omega

private theorem squareCell_last (i : Fin (n + 1)) :
    (squareCell n i).val.val + 2 = n + 3 ↔ i = Fin.last n := by
  rw [Fin.ext_iff]
  change i.val + 1 + 2 = n + 3 ↔ i.val = n
  omega

theorem pull_valid (allowed : Q → S → Instruction Q S → Bool) (initial accepting : CellTest Q S)
    (inner : Boundary.Interior (n + 3) → Boundary.Interior (n + 3) → Window (Cell Q S))
    (ok : Boundary.InteriorValid (boundaryRules allowed initial accepting) inner) :
    MachineTableau (fun q s step => allowed q s step = true) (pullSquare inner) ∧
      (∀ i, initial (project (centerRow (pullSquare inner) 0 i)) = true) ∧
      (∀ i, accepting (project (centerRow (pullSquare inner) (Fin.last n) i)) = true) := by
  have west (t : Fin (n + 1)) := ok.west (squareCell n t) (squareCell n 0) ((squareCell_first 0).mpr rfl)
  have east (t : Fin (n + 1)) := ok.east (squareCell n t) (squareCell n (Fin.last n)) ((squareCell_last _).mpr rfl)
  have horizontal (t i j : Fin (n + 1)) (next : i.val + 1 = j.val) :=
    ok.row (squareCell n t) (squareCell n i) (squareCell n j) ((squareCell_next _ _).mpr next)
  simp only [boundaryRules, decide_eq_true_eq] at west east
  simp only [boundaryRules, Bool.and_eq_true, decide_eq_true_eq] at horizontal
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro t
    exact ⟨(west t).1, (east t).1, fun i j next => (horizontal t i j next).1⟩
  · intro t u next i
    apply (vertical_iff allowed initial accepting _ _).mp
    exact ok.column (squareCell n t) (squareCell n u) (squareCell n i) ((squareCell_next _ _).mpr next)
  · intro t
    exact ⟨(west t).2, (east t).2, fun i j next => (horizontal t i j next).2⟩
  · intro i
    exact ok.north (squareCell n 0) (squareCell n i) ((squareCell_first 0).mpr rfl)
  · intro i
    exact ok.south (squareCell n (Fin.last n)) (squareCell n i) ((squareCell_last _).mpr rfl)

theorem push_valid (allowed : Q → S → Instruction Q S → Bool) (initial accepting : CellTest Q S)
    (tiles : Tiles Q S n n) (ok : MachineTableau (fun q s step => allowed q s step = true) tiles)
    (first : ∀ i, initial (project (centerRow tiles 0 i)) = true)
    (last : ∀ i, accepting (project (centerRow tiles (Fin.last n) i)) = true) :
    Boundary.InteriorValid (boundaryRules allowed initial accepting) (pushSquare tiles) := by
  constructor
  · intro t i j next
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    obtain ⟨j, rfl⟩ := (squareCell n).surjective j
    have edge := (squareCell_next i j).mp next
    simpa only [pushSquare, Equiv.symm_apply_apply, boundaryRules, centerRow, Bool.and_eq_true, decide_eq_true_eq] using
      And.intro ((ok.windows.row t).adjacent i j edge) ((ok.heads t).adjacent i j edge)
  · intro t u i next
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨u, rfl⟩ := (squareCell n).surjective u
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    simp only [pushSquare, Equiv.symm_apply_apply]
    exact (vertical_iff allowed initial accepting _ _).mpr (ok.windows.transition t u ((squareCell_next t u).mp next) i)
  · intro t i pos
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    have eq := (squareCell_first t).mp pos
    simpa only [pushSquare, Equiv.symm_apply_apply, eq, boundaryRules, centerRow] using first i
  · intro t i pos
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    have eq := (squareCell_last t).mp pos
    simpa only [pushSquare, Equiv.symm_apply_apply, eq, boundaryRules, centerRow] using last i
  · intro t i pos
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    have eq := (squareCell_first i).mp pos
    simpa only [pushSquare, Equiv.symm_apply_apply, eq, boundaryRules, centerRow, decide_eq_true_eq] using
      And.intro (ok.windows.row t).first (ok.heads t).first
  · intro t i pos
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    have eq := (squareCell_last i).mp pos
    simpa only [pushSquare, Equiv.symm_apply_apply, eq, boundaryRules, centerRow, decide_eq_true_eq] using
      And.intro (ok.windows.row t).last (ok.heads t).last

/-- A square with one fixed corner tile and a one-cell frame represents
machine runs with one step per interior row transition. Its rules depend
only on the machine and the local endpoint tests. -/
theorem square_iff_run (n : Nat) (allowed : Q → S → Instruction Q S → Bool)
    (initial accepting : CellTest Q S) :
    (∃ t : Fin (n + 3) → Fin (n + 3) → Boundary.Tile (Window (Cell Q S)),
      Boundary.Valid (boundaryRules allowed initial accepting) t) ↔
    ∃ configs : Fin (n + 1) → Config Q S n,
      Run (fun q s step => allowed q s step = true) configs ∧
      (∀ i, initial ((configs 0).projected i) = true) ∧
      (∀ i, accepting ((configs (Fin.last n)).projected i) = true) := by
  constructor
  · rintro ⟨tiles, valid⟩
    obtain ⟨inner, legal, _⟩ := Boundary.extract_interior valid (by omega)
    obtain ⟨ok, first, last⟩ := pull_valid allowed initial accepting inner legal
    obtain ⟨configs, actions, run, eq⟩ := tableau_extract _ _ ok
    refine ⟨configs, run, ?_, ?_⟩
    · intro i
      simpa only [eq, centerRow, TapeWindow.atCell, project_annotated] using first i
    · intro i
      simpa only [eq, centerRow, TapeWindow.atCell, project_annotated] using last i
  · rintro ⟨configs, run, first, last⟩
    obtain ⟨actions, ok⟩ := tableau_of_run _ configs run
    let tiles : Tiles Q S n n := fun t => TapeWindow.atCell ((configs t).annotated (actions t))
    refine ⟨Boundary.framed (pushSquare tiles), Boundary.framed_valid (push_valid _ _ _ tiles ok ?_ ?_) (by omega)⟩
    · intro i
      simpa only [tiles, centerRow, TapeWindow.atCell, project_annotated] using first i
    · intro i
      simpa only [tiles, centerRow, TapeWindow.atCell, project_annotated] using last i

theorem square_input_iff_run [Fintype Q] [Fintype S] (n : Nat)
    (allowed : Q → S → Instruction Q S → Bool) (initial accepting : CellTest Q S)
    (code : MachineTile Q S ≃ Fin (Fintype.card (MachineTile Q S))) :
    FullTiling (squareInput allowed initial accepting code n).grid ↔
    ∃ configs : Fin (n + 1) → Config Q S n,
      Run (fun q s step => allowed q s step = true) configs ∧
      (∀ i, initial ((configs 0).projected i) = true) ∧
      (∀ i, accepting ((configs (Fin.last n)).projected i) = true) := by
  rw [squareInput, Boundary.language]
  exact square_iff_run n allowed initial accepting

end NPOracle.GridTiling.TapeMachine
