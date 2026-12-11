import Theoretical.Tiling.TilingBoundaryModel

namespace NPOracle.GridTiling.Boundary

variable {α : Type} {n : Nat} {R : Rules α} {t : Fin n → Fin n → Tile α}

private theorem west_column (ok : Valid R t) {i j : Fin n} (atWest : t i j = .west) : j.val = 0 := by
  by_contra h
  let p : Fin n := ⟨j.val - 1, by omega⟩
  have edge := ok.row i p j (by dsimp [p]; omega)
  rw [atWest] at edge
  cases t i p <;> simp [horizontal] at edge

private theorem east_column (ok : Valid R t) {i j : Fin n} (atEast : t i j = .east) : j.val + 1 = n := by
  by_contra h
  let p : Fin n := ⟨j.val + 1, by omega⟩
  have edge := ok.row i j p rfl
  rw [atEast] at edge
  cases t i p <;> simp [horizontal] at edge

private theorem north_row (ok : Valid R t) {i j : Fin n} (atNorth : t i j = .north) : i.val = 0 := by
  by_contra h
  let p : Fin n := ⟨i.val - 1, by omega⟩
  have edge := ok.column p i j (by dsimp [p]; omega)
  rw [atNorth] at edge
  cases t p j <;> simp [vertical] at edge

private theorem south_row (ok : Valid R t) {i j : Fin n} (atSouth : t i j = .south) : i.val + 1 = n := by
  by_contra h
  let p : Fin n := ⟨i.val + 1, by omega⟩
  have edge := ok.column i p j rfl
  rw [atSouth] at edge
  cases t p j <;> simp [vertical] at edge

private theorem horizontal_corner {a : Tile α}
    (edge : horizontal R .corner a = true ∨ horizontal R a .corner = true) :
    a = .north ∨ a = .south := by
  cases a <;> simp_all [horizontal]

private theorem vertical_corner {a : Tile α}
    (edge : vertical R .corner a = true ∨ vertical R a .corner = true) : a = .west ∨ a = .east := by
  cases a <;> simp_all [vertical]

private theorem no_corner_in_middle_row (ok : Valid R t) {i j : Fin n} (mid : Middle i) :
    t i j ≠ .corner := by
  intro atCorner
  obtain ⟨lower, upper⟩ := mid
  have neighbor : ∃ p, horizontal R .corner (t i p) = true ∨ horizontal R (t i p) .corner = true := by
    by_cases h : j.val = 0
    · let p : Fin n := ⟨1, by omega⟩
      refine ⟨p, Or.inl ?_⟩
      simpa [atCorner] using ok.row i j p (by simp [p, h])
    · let p : Fin n := ⟨j.val - 1, by omega⟩
      refine ⟨p, Or.inr ?_⟩
      simpa [atCorner] using ok.row i p j (by dsimp [p]; omega)
  obtain ⟨p, edge⟩ := neighbor
  rcases horizontal_corner edge with hn | hs
  · exact (Nat.ne_of_gt lower) (north_row ok hn)
  · exact (Nat.ne_of_lt upper) (south_row ok hs)

private theorem no_corner_in_middle_column (ok : Valid R t) {i j : Fin n} (mid : Middle j) :
    t i j ≠ .corner := by
  intro atCorner
  obtain ⟨lower, upper⟩ := mid
  have neighbor : ∃ p, vertical R .corner (t p j) = true ∨ vertical R (t p j) .corner = true := by
    by_cases h : i.val = 0
    · let p : Fin n := ⟨1, by omega⟩
      refine ⟨p, Or.inl ?_⟩
      simpa [atCorner] using ok.column i p j (by simp [p, h])
    · let p : Fin n := ⟨i.val - 1, by omega⟩
      refine ⟨p, Or.inr ?_⟩
      simpa [atCorner] using ok.column p i j (by dsimp [p]; omega)
  obtain ⟨p, edge⟩ := neighbor
  rcases vertical_corner edge with hw | he
  · exact (Nat.ne_of_gt lower) (west_column ok hw)
  · exact (Nat.ne_of_lt upper) (east_column ok he)

private theorem edge_run (f : Fin n → Tile α) (marker : Tile α)
    (atZero : ∀ j, j.val = 0 → f j = .corner)
    (first : ∀ j k, j.val + 1 = k.val → f j = .corner → f k = marker)
    (next : ∀ j k, j.val + 1 = k.val → f j = marker → f k = marker ∨ f k = .corner)
    (exclude : ∀ j, Middle j → f j ≠ .corner) (j : Fin n) (mid : Middle j) :
    f j = marker := by
  obtain ⟨v, hv⟩ := j
  induction v with
  | zero => exact (Nat.lt_irrefl _ mid.1).elim
  | succ v ih =>
      let p : Fin n := ⟨v, by omega⟩
      by_cases h : v = 0
      · exact first p _ rfl (atZero p h)
      · have mp : Middle p := by
          obtain ⟨_, upper⟩ := mid
          exact ⟨Nat.pos_of_ne_zero h, by dsimp [p] at *; omega⟩
        exact (next p _ rfl (ih _ mp)).resolve_right (exclude _ mid)

/-- The four corner constraints force the four straight boundary labels.
The remaining cells carry interior tiles. -/
theorem forced_boundary (ok : Valid R t) (hn : 1 < n) :
    (∀ i j, i.val = 0 → Middle j → t i j = .north) ∧
    (∀ i j, i.val + 1 = n → Middle j → t i j = .south) ∧
    (∀ i j, Middle i → j.val = 0 → t i j = .west) ∧
    (∀ i j, Middle i → j.val + 1 = n → t i j = .east) ∧
    ∀ i j, Middle i → Middle j → ∃ a, t i j = .interior a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j top hj
    refine edge_run (t i) .north (fun k hk => ok.corners i k (.inl top) (.inl hk))
      (fun k l h start => ?_) (fun k l h start => ?_) (fun k hk => no_corner_in_middle_column ok hk) j hj
    · rcases horizontal_corner (.inl (start ▸ ok.row i k l h)) with hnorth | hsouth
      · exact hnorth
      · exact (by have := south_row ok hsouth; omega : False).elim
    · have edge := ok.row i k l h
      rw [start] at edge
      cases atCell : t i l <;> simp [atCell, horizontal] at edge ⊢
  · intro i j bottom hj
    refine edge_run (t i) .south (fun k hk => ok.corners i k (.inr bottom) (.inl hk))
      (fun k l h start => ?_) (fun k l h start => ?_) (fun k hk => no_corner_in_middle_column ok hk) j hj
    · rcases horizontal_corner (.inl (start ▸ ok.row i k l h)) with hnorth | hsouth
      · exact (by have := north_row ok hnorth; omega : False).elim
      · exact hsouth
    · have edge := ok.row i k l h
      rw [start] at edge
      cases atCell : t i l <;> simp [atCell, horizontal] at edge ⊢
  · intro i j hi left
    refine edge_run (fun k => t k j) .west (fun k hk => ok.corners k j (.inl hk) (.inl left))
      (fun k l h start => ?_) (fun k l h start => ?_) (fun k hk => no_corner_in_middle_row ok hk) i hi
    · rcases vertical_corner (.inl (start ▸ ok.column k l j h)) with hwest | heast
      · exact hwest
      · exact (by have := east_column ok heast; omega : False).elim
    · have edge := ok.column k l j h
      rw [start] at edge
      cases atCell : t l j <;> simp [atCell, vertical] at edge ⊢
  · intro i j hi right
    refine edge_run (fun k => t k j) .east (fun k hk => ok.corners k j (.inl hk) (.inr right))
      (fun k l h start => ?_) (fun k l h start => ?_) (fun k hk => no_corner_in_middle_row ok hk) i hi
    · rcases vertical_corner (.inl (start ▸ ok.column k l j h)) with hwest | heast
      · exact (by have := west_column ok hwest; omega : False).elim
      · exact heast
    · have edge := ok.column k l j h
      rw [start] at edge
      cases atCell : t l j <;> simp [atCell, vertical] at edge ⊢
  · intro i j hi hj
    have nc := no_corner_in_middle_row ok (j := j) hi
    cases atCell : t i j with
    | corner => exact (nc atCell).elim
    | north => exact (Nat.ne_of_gt hi.1 (north_row ok atCell)).elim
    | south => exact (Nat.ne_of_lt hi.2 (south_row ok atCell)).elim
    | west => exact (Nat.ne_of_gt hj.1 (west_column ok atCell)).elim
    | east => exact (Nat.ne_of_lt hj.2 (east_column ok atCell)).elim
    | interior a => exact ⟨a, rfl⟩

theorem language [Fintype α] (R : Rules α) (n : Nat)
    (code : Tile α ≃ Fin (Fintype.card (Tile α))) :
    FullTiling (input R n code).grid ↔ ∃ t : Fin n → Fin n → Tile α, Valid R t := by
  constructor
  · rintro ⟨label, corners, edges⟩
    refine ⟨fun i j => code.symm (label (i, j)), ?_⟩
    constructor
    · intro i j hi hj
      exact (congrArg code.symm (corners (i, j) ⟨hi, hj⟩)).trans (code.symm_apply_apply _)
    · intro i j k adj
      exact edges false (i, j) (i, k) ⟨rfl, adj⟩
    · intro i j k adj
      exact edges true (i, k) (j, k) ⟨rfl, adj⟩
  · rintro ⟨t, ok⟩
    refine ⟨fun p => code (t p.1 p.2), ?_, ?_⟩
    · intro p hc
      exact congrArg code (ok.corners p.1 p.2 hc.1 hc.2)
    · rintro v ⟨i, j⟩ ⟨k, l⟩ adj
      cases v
      · obtain ⟨same, consecutive⟩ := adj
        have sameRow : i = k := Fin.ext (congrArg (@Fin.val (2 ^ n.size)) same)
        subst k
        simpa [permitted, TilingInput.grid, input] using ok.row i j l consecutive
      · obtain ⟨same, consecutive⟩ := adj
        have sameColumn : j = l := Fin.ext (congrArg (@Fin.val (2 ^ n.size)) same)
        subst l
        simpa [permitted, TilingInput.grid, input] using ok.column i k j consecutive

end NPOracle.GridTiling.Boundary
