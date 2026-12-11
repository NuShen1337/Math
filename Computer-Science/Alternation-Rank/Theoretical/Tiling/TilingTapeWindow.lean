import Theoretical.Tiling.TilingTapeWindowModel

namespace NPOracle.GridTiling.TapeWindow

variable {A : Type} {n time : Nat}

private theorem left_neighbor (row : Fin (n + 1) → A) {i j : Fin (n + 1)} (next : i.val + 1 = j.val) :
    (atCell row j).left = some (row i) := by
  have positive : 0 < j.val := by omega
  simp only [atCell, dite_eq_left positive]
  exact congrArg (some ∘ row) (Fin.ext (by change j.val - 1 = i.val; omega))

private theorem right_neighbor (row : Fin (n + 1) → A) {i j : Fin (n + 1)} (next : i.val + 1 = j.val) :
    (atCell row i).right = some (row j) := by
  have fits : i.val + 1 < n + 1 := by rw [next]; exact j.isLt
  simp only [atCell, dite_eq_left fits]
  exact congrArg (some ∘ row) (Fin.ext next)

theorem atCell_consistent (row : Fin (n + 1) → A) :
    Consistent (atCell row) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [atCell]
  · simp [atCell]
  · intro i j next
    exact ⟨right_neighbor row next, left_neighbor row next⟩

/-- Adjacent overlap and the endpoint conditions uniquely determine all
neighbor symbols from the centers. -/
theorem determined_by_centers (windows : Fin (n + 1) → Window A) (ok : Consistent windows) :
    windows = atCell (fun i => (windows i).center) := by
  funext i
  apply Window.ext
  · by_cases positive : 0 < i.val
    · let previous : Fin (n + 1) := ⟨i.val - 1, by omega⟩
      have eq : previous.val + 1 = i.val := by dsimp [previous]; omega
      exact (ok.adjacent previous i eq).2.trans (left_neighbor (fun j => (windows j).center) eq).symm
    · have first : i = 0 := Fin.ext (by change i.val = 0; omega)
      subst i
      simpa [atCell] using ok.first
  · rfl
  · by_cases fits : i.val + 1 < n + 1
    · let following : Fin (n + 1) := ⟨i.val + 1, fits⟩
      exact (ok.adjacent i following rfl).1.trans
        (right_neighbor (fun j => (windows j).center) (i := i) (j := following) rfl).symm
    · have last : i = Fin.last n := Fin.ext (by change i.val = n; omega)
      subst i
      simpa [atCell] using ok.last

/-- Local tiling constraints represent exactly the time evolution of the
radius-one rule. This includes nondeterministic rules. -/
theorem tableau_iff_feed (rule : LocalRule A) (tiles : Fin (time + 1) → Fin (n + 1) → Window A) :
    Tableau rule tiles ↔ ∃ rows : Fin (time + 1) → Fin (n + 1) → A,
      Feed rule rows ∧ tiles = fun t => atCell (rows t) := by
  constructor
  · intro valid
    let rows (t : Fin (time + 1)) (i : Fin (n + 1)) := (tiles t i).center
    have eq (t : Fin (time + 1)) : tiles t = atCell (rows t) := determined_by_centers _ (valid.row t)
    refine ⟨rows, ?_, funext eq⟩
    intro t u next i
    have legal := valid.transition t u next i
    rw [eq t] at legal
    exact legal
  · rintro ⟨rows, compatible, rfl⟩
    exact ⟨fun t => atCell_consistent (rows t), compatible⟩

end NPOracle.GridTiling.TapeWindow
