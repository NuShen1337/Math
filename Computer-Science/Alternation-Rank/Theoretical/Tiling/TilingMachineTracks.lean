import Theoretical.Tiling.TilingMachineTracksModel
import Theoretical.Tiling.TilingMachineSquare
import Theoretical.Tiling.TilingTwoTracks

namespace NPOracle.GridTiling.TapeMachine

open TapeWindow (Window atCell)

variable {Q₁ S₁ Q₂ S₂ : Type} {n : Nat}

private theorem rev_squareCell (i : Fin (n + 1)) :
    Boundary.interiorRev (squareCell n i) = squareCell n i.rev := by
  apply Subtype.ext
  apply Fin.ext
  change (n + 3 - ((i.val + 1) + 1)) = i.rev.val + 1
  rw [Fin.val_rev]
  have := i.isLt
  omega

private theorem left_is_none {A : Type} (row : Fin (n + 1) → Window A)
    (ok : TapeWindow.Consistent row) (i : Fin (n + 1)) :
    (row i).left.isNone = decide (i = 0) := by
  rw [TapeWindow.determined_by_centers row ok]
  by_cases eq : i = 0
  · subst i
    simp [atCell]
  · have pos : 0 < i.val := by
      by_contra no
      exact eq (Fin.ext (by change i.val = 0; omega))
    simp [atCell, pos, eq]

private theorem run_projection {Q S : Type} {tiles : Tiles Q S n n}
    {configs : Fin (n + 1) → Config Q S n} {actions : Fin (n + 1) → Instruction Q S}
    (eq : tiles = fun t => atCell ((configs t).annotated (actions t))) (t i : Fin (n + 1)) :
    project (tiles t i).center = (configs t).projected i := by
  simpa only [eq, atCell] using project_annotated (configs t) (actions t) i

variable [DecidableEq Q₁] [DecidableEq S₁] [DecidableEq Q₂] [DecidableEq S₂]
variable [Fintype Q₁] [Fintype S₁] [Fintype Q₂] [Fintype S₂]

/-- Equivalence for two machines running in opposite directions on a
square. The top tests the first start and the second finish. The bottom
can feed the first output tape to the second initial tape. -/
theorem track_input_iff_runs (n : Nat)
    (first : Q₁ → S₁ → Instruction Q₁ S₁ → Bool) (second : Q₂ → S₂ → Instruction Q₂ S₂ → Bool)
    (top bottom : JointTest Q₁ S₁ Q₂ S₂)
    (code : TrackTile Q₁ S₁ Q₂ S₂ ≃ Fin (Fintype.card (TrackTile Q₁ S₁ Q₂ S₂))) :
    FullTiling (trackInput first second top bottom code n).grid ↔
    ∃ (down : Fin (n + 1) → Config Q₁ S₁ n) (up : Fin (n + 1) → Config Q₂ S₂ n),
      Run (fun q s a => first q s a = true) down ∧
      Run (fun q s a => second q s a = true) up ∧
      (∀ i, top (decide (i = 0)) ((down 0).projected i) ((up (Fin.last n)).projected i) = true) ∧
      (∀ i, bottom (decide (i = 0)) ((down (Fin.last n)).projected i) ((up 0).projected i) = true) := by
  unfold trackInput trackRules
  rw [Boundary.two_track_square_iff _ (by omega)]
  constructor
  · rintro ⟨p, q, h⟩
    obtain ⟨downValid, _, _⟩ := pull_valid first (fun _ => true) (fun _ => true) p h.forward
    obtain ⟨upValid, _, _⟩ := pull_valid second (fun _ => true) (fun _ => true) q h.backward
    obtain ⟨down, _, downRun, downEq⟩ := tableau_extract _ _ downValid
    obtain ⟨up, _, upRun, upEq⟩ := tableau_extract _ _ upValid
    refine ⟨down, up, downRun, upRun, ?_, ?_⟩
    · intro i
      have ok := h.top (squareCell n 0) (squareCell n i) rfl
      simp only [jointWindowTest, rev_squareCell, Fin.rev_zero] at ok
      change top ((pullSquare p 0 i).left.isNone) (project (pullSquare p 0 i).center)
        (project (pullSquare q (Fin.last n) i).center) = true at ok
      rwa [left_is_none _ (downValid.windows.row 0), run_projection downEq, run_projection upEq] at ok
    · intro i
      have ok := h.bottom (squareCell n (Fin.last n)) (squareCell n i) (by change n + 1 + 2 = n + 3; omega)
      simp only [jointWindowTest, rev_squareCell, Fin.rev_last] at ok
      change bottom ((pullSquare p (Fin.last n) i).left.isNone) (project (pullSquare p (Fin.last n) i).center)
        (project (pullSquare q 0 i).center) = true at ok
      rwa [left_is_none _ (downValid.windows.row _), run_projection downEq, run_projection upEq] at ok
  · rintro ⟨down, up, downRun, upRun, topOk, bottomOk⟩
    obtain ⟨downActions, downValid⟩ := tableau_of_run _ down downRun
    obtain ⟨upActions, upValid⟩ := tableau_of_run _ up upRun
    let p : Tiles Q₁ S₁ n n := fun t => atCell ((down t).annotated (downActions t))
    let q : Tiles Q₂ S₂ n n := fun t => atCell ((up t).annotated (upActions t))
    refine ⟨pushSquare p, pushSquare q, ?_⟩
    refine ⟨push_valid first (fun _ => true) (fun _ => true) p downValid (fun _ => rfl) (fun _ => rfl),
      push_valid second (fun _ => true) (fun _ => true) q upValid (fun _ => rfl) (fun _ => rfl), ?_, ?_⟩
    · intro t i pos
      obtain ⟨t, rfl⟩ := (squareCell n).surjective t
      obtain ⟨i, rfl⟩ := (squareCell n).surjective i
      have start : t = 0 := by
        apply Fin.ext
        change t.val + 1 = 1 at pos
        change t.val = 0
        omega
      subst t
      simp only [jointWindowTest, rev_squareCell, Fin.rev_zero, pushSquare, Equiv.symm_apply_apply]
      rw [left_is_none _ (downValid.windows.row 0), run_projection (tiles := p) rfl, run_projection (tiles := q) rfl]
      exact topOk i
    · intro t i pos
      obtain ⟨t, rfl⟩ := (squareCell n).surjective t
      obtain ⟨i, rfl⟩ := (squareCell n).surjective i
      have finish : t = Fin.last n := by
        apply Fin.ext
        change t.val + 1 + 2 = n + 3 at pos
        change t.val = n
        omega
      subst t
      simp only [jointWindowTest, rev_squareCell, Fin.rev_last, pushSquare, Equiv.symm_apply_apply]
      rw [left_is_none _ (downValid.windows.row _), run_projection (tiles := p) rfl, run_projection (tiles := q) rfl]
      exact bottomOk i

private theorem start_projection {Q S : Type} (tape : Fin (n + 1) → S) (q : Q) (i : Fin (n + 1)) :
    (startConfig tape q).projected i = (tape i, if decide (i = 0) then some q else none) := by
  by_cases hit : i = 0 <;> simp [Config.projected, startConfig, hit]

private theorem head_test {Q S : Type} (c : Config Q S n) (test : Q → Bool) :
    (∀ i, (c.projected i).2.elim true test = true) ↔ test c.control = true := by
  constructor
  · intro all
    simpa [Config.projected] using all c.head
  · intro yes i
    by_cases here : i = c.head <;> simp [Config.projected, here, yes]

/-- The two-track construction starts with a blank tape, transfers its
output to the second machine, and tests the latter's final control. -/
theorem track_input_iff_accepts (n : Nat)
    (first : Q₁ → S₁ → Instruction Q₁ S₁ → Bool) (second : Q₂ → S₂ → Instruction Q₂ S₂ → Bool)
    (blank : S₁) (start₁ : Q₁) (start₂ : Q₂) (transfer : S₁ → S₂) (accepts : Q₂ → Bool)
    (code : TrackTile Q₁ S₁ Q₂ S₂ ≃ Fin (Fintype.card (TrackTile Q₁ S₁ Q₂ S₂))) :
    FullTiling (trackInput first second (blankStartAcceptEnd blank start₁ accepts)
      (copyAtBottom transfer start₂) code n).grid ↔
    ∃ (down : Fin (n + 1) → Config Q₁ S₁ n) (up : Fin (n + 1) → Config Q₂ S₂ n),
      Run (fun q s a => first q s a = true) down ∧
      Run (fun q s a => second q s a = true) up ∧
      down 0 = startConfig (fun _ => blank) start₁ ∧
      up 0 = startConfig (transfer ∘ (down (Fin.last n)).tape) start₂ ∧
      accepts (up (Fin.last n)).control = true := by
  rw [track_input_iff_runs]
  constructor
  · rintro ⟨down, up, forward, backward, top, bottom⟩
    simp only [blankStartAcceptEnd, Bool.and_eq_true, decide_eq_true_eq] at top
    simp only [copyAtBottom, decide_eq_true_eq] at bottom
    refine ⟨down, up, forward, backward, projected_injective (funext fun i => ?_),
      projected_injective (funext fun i => ?_), (head_test _ accepts).mp fun i => (top i).2⟩
    · rw [start_projection]
      apply Prod.ext (top i).1.1
      simpa only [decide_eq_true_eq] using (top i).1.2
    · rw [start_projection]
      apply Prod.ext (bottom i).1
      simpa only [decide_eq_true_eq] using (bottom i).2
  · rintro ⟨down, up, forward, backward, startDown, startUp, finish⟩
    refine ⟨down, up, forward, backward, ?_, ?_⟩
    · intro i
      have first : (startConfig (fun _ => blank) start₁).projected i =
          ((down 0).projected i) := congrFun (congrArg Config.projected startDown.symm) i
      have accept := (head_test _ accepts).mpr finish i
      rw [start_projection] at first
      simpa [blankStartAcceptEnd, ← first] using accept
    · intro i
      have second : (startConfig (transfer ∘ (down (Fin.last n)).tape) start₂).projected i =
          ((up 0).projected i) := congrFun (congrArg Config.projected startUp.symm) i
      rw [start_projection] at second
      simp only [copyAtBottom, decide_eq_true_eq, ← second]
      exact ⟨rfl, True.intro⟩

end NPOracle.GridTiling.TapeMachine
