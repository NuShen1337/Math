import Theoretical.Machines.Core.StackMicrostepSquareModel
import Theoretical.Machines.Core.StackMicrostepTableau
import Theoretical.Tiling.TilingBoundaryInterior

namespace NPOracle.StackMicrostep

open GridTiling GridTiling.TapeMachine

variable {K Λ σ Choice : Type} {Γ : K → Type} {n : Nat}
variable [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice}

private theorem adjacentSquare (i j : Fin (n + 1)) :
    (squareCell n i).val.val + 1 = (squareCell n j).val.val ↔ i.val + 1 = j.val := by
  change i.val + 1 + 1 = j.val + 1 ↔ _
  omega

private theorem firstSquare (i : Fin (n + 1)) : (squareCell n i).val.val = 1 ↔ i = 0 := by
  rw [Fin.ext_iff]
  change i.val + 1 = 1 ↔ i.val = 0
  omega

private theorem lastSquare (i : Fin (n + 1)) :
    (squareCell n i).val.val + 2 = n + 3 ↔ i = Fin.last n := by
  rw [Fin.ext_iff]
  change i.val + 1 + 2 = n + 3 ↔ i.val = n
  omega

theorem view_valid_square {top bottom : StackTile program → Bool}
    {inner : Boundary.Track (StackTile program) (n + 3)}
    (valid : Boundary.InteriorValid (squareRules top bottom) inner) :
    TableauValid (viewSquare inner) ∧
      (∀ i, top (viewSquare inner 0 i) = true) ∧
      (∀ i, bottom (viewSquare inner (Fin.last n) i) = true) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · simpa only [viewSquare, squareRules, decide_eq_true_eq] using
        valid.west (squareCell n t) (squareCell n 0) ((firstSquare _).mpr rfl)
    · simpa only [viewSquare, squareRules, decide_eq_true_eq] using
        valid.east (squareCell n t) (squareCell n (Fin.last n)) ((lastSquare _).mpr rfl)
    · intro i j next
      simpa only [viewSquare, squareRules, decide_eq_true_eq] using
        valid.row (squareCell n t) (squareCell n i) (squareCell n j) ((adjacentSquare _ _).mpr next)
  · intro t u next i
    simpa only [viewSquare, squareRules, decide_eq_true_eq] using
      valid.column (squareCell n t) (squareCell n u) (squareCell n i) ((adjacentSquare _ _).mpr next)
  · intro i
    exact valid.north (squareCell n 0) (squareCell n i) ((firstSquare _).mpr rfl)
  · intro i
    exact valid.south (squareCell n (Fin.last n)) (squareCell n i) ((lastSquare _).mpr rfl)

theorem build_valid_square {top bottom : StackTile program → Bool} {view : Tableau program n n}
    (valid : TableauValid view) (north : ∀ i, top (view 0 i) = true)
    (south : ∀ i, bottom (view (Fin.last n) i) = true) :
    Boundary.InteriorValid (squareRules top bottom) (squareFromView view) := by
  constructor
  · intro t i j next
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    obtain ⟨j, rfl⟩ := (squareCell n).surjective j
    simpa only [squareFromView, Equiv.symm_apply_apply, squareRules, decide_eq_true_eq] using
      (valid.rows t).adjacent i j ((adjacentSquare _ _).mp next)
  · intro t u i next
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨u, rfl⟩ := (squareCell n).surjective u
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    simpa only [squareFromView, Equiv.symm_apply_apply, squareRules, decide_eq_true_eq] using
      valid.shift t u ((adjacentSquare _ _).mp next) i
  · intro t i edge
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    simp only [squareFromView, Equiv.symm_apply_apply, squareRules, (firstSquare _).mp edge, north]
  · intro t i edge
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    simp only [squareFromView, Equiv.symm_apply_apply, squareRules, (lastSquare _).mp edge, south]
  · intro t i edge
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    simpa only [squareFromView, Equiv.symm_apply_apply, squareRules, decide_eq_true_eq,
      (firstSquare _).mp edge] using (valid.rows t).west
  · intro t i edge
    obtain ⟨t, rfl⟩ := (squareCell n).surjective t
    obtain ⟨i, rfl⟩ := (squareCell n).surjective i
    simpa only [squareFromView, Equiv.symm_apply_apply, squareRules, decide_eq_true_eq,
      (lastSquare _).mp edge] using (valid.rows t).east

theorem square_iff_tableau [Fintype K] [Fintype σ] [∀ k, Fintype (Γ k)]
    (n : Nat) (top bottom : StackTile program → Bool)
    (code : Boundary.Tile (StackTile program) ≃ Fin (Fintype.card (Boundary.Tile (StackTile program)))) :
    FullTiling (Boundary.input (squareRules top bottom) (n + 3) code).grid ↔
    ∃ view : Tableau program n n, TableauValid view ∧ (∀ i, top (view 0 i) = true) ∧
      (∀ i, bottom (view (Fin.last n) i) = true) := by
  rw [Boundary.interior_language _ _ (by omega) code]
  constructor
  · rintro ⟨inner, legal⟩
    exact ⟨viewSquare inner, view_valid_square legal⟩
  · rintro ⟨view, legal, north, south⟩
    exact ⟨squareFromView view, build_valid_square legal north south⟩

end NPOracle.StackMicrostep
