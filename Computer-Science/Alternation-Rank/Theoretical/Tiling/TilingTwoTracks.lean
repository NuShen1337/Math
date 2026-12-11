import Theoretical.Tiling.TilingTwoTracksModel
import Theoretical.Tiling.TilingBoundaryInterior

namespace NPOracle.GridTiling.Boundary

variable {A B : Type} {n : Nat}

@[simp] theorem interiorRev_involutive (i : Interior n) : interiorRev (interiorRev i) = i :=
  Subtype.ext (Fin.rev_rev i.val)

theorem interiorRev_adjacent (i j : Interior n) :
    (interiorRev j).val.val + 1 = (interiorRev i).val.val ↔ i.val.val + 1 = j.val.val := by
  have li := i.val.isLt
  have lj := j.val.isLt
  simp only [interiorRev, Fin.val_rev]
  omega

private theorem and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  simp only [Bool.and_eq_true]

theorem join_tracks_valid_iff (first : Rules A) (second : Rules B) (top bottom : A → B → Bool)
    (down : Track A n) (up : Track B n) :
    InteriorValid (twoTrackRules first second top bottom) (joinTracks down up) ↔
      OppositeTracks first second top bottom down up := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩,
      ⟨?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩, h.north, h.south⟩
    · intro t i j next
      exact (and_true.mp (h.row t i j next)).1
    · intro t u i next
      exact (and_true.mp (h.column t u i next)).1
    · intro t i pos
      exact (and_true.mp (h.west t i pos)).1
    · intro t i pos
      exact (and_true.mp (h.east t i pos)).1
    · intro t i j next
      simpa only [joinTracks, interiorRev_involutive, withoutEndpoints] using
        (and_true.mp (h.row (interiorRev t) i j next)).2
    · intro t u i next
      simpa only [joinTracks, interiorRev_involutive, withoutEndpoints] using
        (and_true.mp (h.column (interiorRev u) (interiorRev t) i ((interiorRev_adjacent t u).mpr next))).2
    · intro t i pos
      simpa only [joinTracks, interiorRev_involutive, withoutEndpoints] using
        (and_true.mp (h.west (interiorRev t) i pos)).2
    · intro t i pos
      simpa only [joinTracks, interiorRev_involutive, withoutEndpoints] using
        (and_true.mp (h.east (interiorRev t) i pos)).2
  · intro h
    refine ⟨?_, ?_, h.top, h.bottom, ?_, ?_⟩
    · intro t i j next
      exact and_true.mpr ⟨h.forward.row t i j next, h.backward.row (interiorRev t) i j next⟩
    · intro t u i next
      exact and_true.mpr ⟨h.forward.column t u i next,
        h.backward.column (interiorRev u) (interiorRev t) i ((interiorRev_adjacent t u).mpr next)⟩
    · intro t i pos
      exact and_true.mpr ⟨h.forward.west t i pos, h.backward.west (interiorRev t) i pos⟩
    · intro t i pos
      exact and_true.mpr ⟨h.forward.east t i pos, h.backward.east (interiorRev t) i pos⟩

theorem two_track_square_iff [Fintype A] [Fintype B] (size : Nat) (big : 2 < size)
    (first : Rules A) (second : Rules B) (top bottom : A → B → Bool)
    (code : Tile (A × B) ≃ Fin (Fintype.card (Tile (A × B)))) :
    FullTiling (input (twoTrackRules first second top bottom) size code).grid ↔
      ∃ down : Track A size, ∃ up : Track B size, OppositeTracks first second top bottom down up := by
  rw [interior_language _ size big code]
  constructor
  · rintro ⟨grid, valid⟩
    let down : Track A size := fun t i => (grid t i).1
    let up : Track B size := fun t i => (grid (interiorRev t) i).2
    have eq : joinTracks down up = grid := by
      funext t i
      simp [joinTracks, down, up]
    exact ⟨down, up, (join_tracks_valid_iff first second top bottom down up).mp (eq ▸ valid)⟩
  · rintro ⟨down, up, steps⟩
    exact ⟨joinTracks down up, (join_tracks_valid_iff first second top bottom down up).mpr steps⟩

end NPOracle.GridTiling.Boundary
