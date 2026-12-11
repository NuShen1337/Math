import Theoretical.Machines.Core.StackMicrostepCounterModel
import Theoretical.Machines.Core.StackMicrostepSquare
import Theoretical.Tiling.TilingDeterministicTrack

namespace NPOracle.StackMicrostep

open GridTiling GridTiling.TapeMachine GridTiling.TapeWindow

variable {K Λ σ Choice : Type} {Γ : K → Type} {n : Nat}
variable [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice}

theorem rev_square_cell (i : Fin (n + 1)) :
    Boundary.interiorRev (squareCell n i) = squareCell n i.rev := by
  apply Subtype.ext
  apply Fin.ext
  change n + 3 - ((i.val + 1) + 1) = i.rev.val + 1
  rw [Fin.val_rev]
  have := i.isLt
  omega

private theorem first_square (i : Fin (n + 1)) : (squareCell n i).val.val = 1 ↔ i = 0 := by
  rw [Fin.ext_iff]
  change i.val + 1 = 1 ↔ i.val = 0
  omega

private theorem last_square (i : Fin (n + 1)) :
    (squareCell n i).val.val + 2 = n + 3 ↔ i = Fin.last n := by
  rw [Fin.ext_iff]
  change i.val + 1 + 2 = n + 3 ↔ i.val = n
  omega

/-- Transfer the common square to its two chronological traces. The
bottom couples the end of the counter to the start of the stack machine. -/
theorem counter_stack_view [Fintype K] [Fintype σ] [∀ k, Fintype (Γ k)] (n : Nat)
    (top bottom : CounterTile → StackTile program → Bool)
    (code : Boundary.Tile (CounterStackTile program) ≃ Fin (Fintype.card (Boundary.Tile (CounterStackTile program)))) :
    FullTiling (counterStackInput n top bottom code).grid ↔
      ∃ down : Tiles BinaryClock.Control BinaryClock.Symbol n n,
      ∃ up : Tableau program n n,
        MachineTableau BinaryClock.AcceptsAction down ∧ TableauValid up ∧
        (∀ i, top (down 0 i) (up (Fin.last n) i) = true) ∧
        (∀ i, bottom (down (Fin.last n) i) (up 0 i) = true) := by
  unfold counterStackInput counterStackRules
  rw [Boundary.two_track_square_iff _ (by omega)]
  constructor
  · rintro ⟨first, second, valid⟩
    obtain ⟨downValid, _, _⟩ :=
      pull_valid BinaryClock.allowed (fun _ => true) (fun _ => true) first valid.forward
    obtain ⟨upValid, _, _⟩ := view_valid_square (top := fun _ => true) (bottom := fun _ => true) valid.backward
    refine ⟨pullSquare first, viewSquare second, downValid, upValid, ?_, ?_⟩
    · intro i
      have h := valid.top (squareCell n 0) (squareCell n i) ((first_square _).mpr rfl)
      simpa only [rev_square_cell, Fin.rev_zero, pullSquare, viewSquare] using h
    · intro i
      have h := valid.bottom (squareCell n (Fin.last n)) (squareCell n i) ((last_square _).mpr rfl)
      simpa only [rev_square_cell, Fin.rev_last, pullSquare, viewSquare] using h
  · rintro ⟨down, up, downValid, upValid, north, south⟩
    refine ⟨pushSquare down, squareFromView up, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact push_valid BinaryClock.allowed (fun _ => true) (fun _ => true) down downValid
        (fun _ => rfl) (fun _ => rfl)
    · exact build_valid_square upValid (fun _ => rfl) (fun _ => rfl)
    · intro t i first
      obtain ⟨row, rfl⟩ := (squareCell n).surjective t
      obtain ⟨cell, rfl⟩ := (squareCell n).surjective i
      have eq := (first_square row).mp first
      simpa only [eq, rev_square_cell, Fin.rev_zero, pushSquare, squareFromView, Equiv.symm_apply_apply] using north cell
    · intro t i last
      obtain ⟨row, rfl⟩ := (squareCell n).surjective t
      obtain ⟨cell, rfl⟩ := (squareCell n).surjective i
      have eq := (last_square row).mp last
      simpa only [eq, rev_square_cell, Fin.rev_last, pushSquare, squareFromView, Equiv.symm_apply_apply] using south cell

end NPOracle.StackMicrostep
