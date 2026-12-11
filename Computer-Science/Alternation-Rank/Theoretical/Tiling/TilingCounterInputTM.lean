import Theoretical.Tiling.TilingCounterInputTMModel
import Theoretical.Tiling.TilingCounterSideTM
import Theoretical.Tiling.TilingInput

namespace NPOracle.GridTiling.TapeMachine.BinaryClock.CounterInputTM

open Turing StateTransition ThresholdEncoding

theorem read_header (I : TilingInput) (side : List Bool) :
    readTilingInput (header I ++ side) = some { I with side := readNat side } := by
  cases I with
  | mk d size corner horizontal vertical =>
    let rows := encodeTable horizontal ++ (encodeTable vertical ++ side)
    have hcut : corner.val < d ∧ 2 * (d * d) ≤ rows.length :=
      ⟨corner.isLt, by simp [rows, Nat.two_mul]⟩
    have hh : readTable rows = horizontal := by
      funext i j
      exact readTable_encode horizontal i j _
    have hv : readTable (rows.drop (d * d)) = vertical := by
      unfold rows
      rw [List.drop_left' (encodeTable_length horizontal)]
      funext i j
      exact readTable_encode vertical i j _
    have hs : rows.drop (2 * (d * d)) = side := by
      unfold rows
      rw [← List.append_assoc, List.drop_left' (by simp [Nat.two_mul] :
        (encodeTable horizontal ++ encodeTable vertical).length = 2 * (d * d))]
    simp only [header, readTilingInput, List.append_assoc, readUnary_encode, bind, Option.bind_some]
    change (if h : corner.val < d ∧ 2 * (d * d) ≤ rows.length then some _ else none) = _
    rw [dite_eq_left hcut, hh, hv, hs]

private theorem prepend_execution (bits word : List Bool) (tail : Code)
    (tapes : ∀ k, List (SideTM.Alphabet k)) (h : tapes .output = word) :
    TM2.stepAux (prepend bits tail) none tapes =
      TM2.stepAux tail none (Function.update tapes .output (bits ++ word)) := by
  induction bits generalizing tail tapes word with
  | nil =>
    have eq : Function.update tapes .output ([] ++ word) = tapes := by
      rw [← h]
      exact Function.update_eq_self _ _
    rw [eq]
    rfl
  | cons b bits ih =>
    rw [prepend, ih (word := word) (tail := .push .output (fun _ => b) tail) (tapes := tapes) h]
    simp only [TM2.stepAux, Function.update_self, Function.update_idem, List.cons_append]

private theorem place_identity (tapes : ∀ k, List (SideTM.Alphabet k)) :
    StackPhaseLink.place sidePhase (fun _ => []) tapes = tapes := by
  funext k
  exact StackPhaseLink.place_here sidePhase (fun _ _ eq => eq) (fun _ => []) tapes k

private theorem image_init (constant raw : List Bool) :
    StackPhaseLink.image sidePhase (fun _ => []) (initList SideTM.machine raw) =
      initList (machine constant) raw := by
  unfold StackPhaseLink.image initList
  rw [place_identity]
  congr 1

private theorem emit_header (constant word : List Bool) :
    (machine constant).step (StackPhaseLink.image sidePhase (fun _ => []) (haltList SideTM.machine word)) =
      some (haltList (machine constant) (constant ++ word)) := by
  have image : StackPhaseLink.image sidePhase (fun _ => []) (haltList SideTM.machine word) =
      (⟨some .header, none, (haltList SideTM.machine word).stk⟩ : Cfg) := by
    unfold StackPhaseLink.image
    congr 1
    exact place_identity _
  change TM2.step (instructions constant)
    (StackPhaseLink.image sidePhase (fun _ => []) (haltList SideTM.machine word)) = _
  rw [image]
  change some (TM2.stepAux (prepend constant (.halt : Code)) none (haltList SideTM.machine word).stk) = _
  rw [prepend_execution constant word _ _ rfl]
  congr 1
  unfold TM2.stepAux haltList
  congr 1
  funext k
  cases k <;> rfl

theorem run_input_word (I : TilingInput) (bits : List Bool) :
    Nonempty (TM2OutputsInTime (machine (header I)) bits (some (inputWord I bits))
      (SideTM.timeBound bits.length + 1)) := by
  obtain ⟨word, eq, _, _, run⟩ := SideTM.run_counter_side bits
  have sides := StackPhaseLink.embed_run sidePhase (fun _ _ h => h) (fun _ => rfl) (fun _ => [])
    SideTM.instructions (instructions (header I)) (fun _ => rfl) run
  rw [image_init] at sides
  have emit : EvalsToInTime (machine (header I)).step
      (StackPhaseLink.image sidePhase (fun _ => []) (haltList SideTM.machine word))
      (some (haltList (machine (header I)) (header I ++ word))) 1 :=
    ⟨⟨1, emit_header _ _⟩, le_rfl⟩
  obtain ⟨sides⟩ := sides
  have all := EvalsToInTime.trans (machine (header I)).step (SideTM.timeBound bits.length) 1 _ _ _ sides emit
  change Nonempty (EvalsToInTime (machine (header I)).step (initList (machine (header I)) bits)
    (some (haltList (machine (header I)) (inputWord I bits))) (SideTM.timeBound bits.length + 1))
  simpa only [inputWord, eq, Option.getD_some, Nat.add_comm 1] using Nonempty.intro all

theorem input_word_polynomial (I : TilingInput) :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id (inputWord I)) := by
  refine ⟨{
    tm := machine (header I)
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 16 * (Polynomial.X + 1)^2 + 1
    outputsFun := ?_ }⟩
  intro bits
  have run := Classical.choice (run_input_word I bits)
  change TM2OutputsInTime (machine (header I)) (bits.map id) (some ((inputWord I bits).map id)) _
  rw [List.map_id, List.map_id]
  simpa [SideTM.timeBound] using run

theorem input_word_length (I : TilingInput) (bits : List Bool) :
    (inputWord I bits).length = (header I).length + bits.length + 3 := by
  obtain ⟨word, eq, size, _⟩ := counter_side_word_exact bits
  simp only [inputWord, eq, Option.getD_some, List.length_append, size, Nat.add_assoc]

theorem side_change {A : Type} [Fintype A] (rules : Boundary.Rules A)
    (code : Boundary.Tile A ≃ Fin (Fintype.card (Boundary.Tile A))) (before after : Nat) :
    { Boundary.input rules before code with side := after } = Boundary.input rules after code := rfl

private theorem language_from_input {raw : List Bool} {I : TilingInput}
    (decoded : readTilingInput raw = some I) : TilingLanguage raw ↔ FullTiling I.grid := by
  simp only [TilingLanguage, decoded, Option.some.injEq, exists_eq_left']

/-- For a fixed second machine, a single finite polynomial-time compiler
produces raw tiling instances that simulate its bounded computation on
the exact payload. -/
theorem fixed_machine_reduction {R A : Type} [DecidableEq R] [DecidableEq A] [Fintype R] [Fintype A]
    (second : R → A → Instruction R A → Bool) (start : R)
    (transfer : Symbol → A) (accepts : R → Bool)
    (code : TrackTile Control Symbol R A ≃ Fin (Fintype.card (TrackTile Control Symbol R A))) :
    let fixed := fixedInput second start transfer accepts code
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id (inputWord fixed)) ∧
    ∀ bits, let n := payloadTime bits
      TilingLanguage (inputWord fixed bits) ↔
      ∃ up : Fin (n + 1) → Config R A n,
        Run (fun q s a => second q s a = true) up ∧
        up 0 = startConfig (fun i => transfer (tapeSymbol (bits ++ [true]) i.val)) start ∧
        accepts (up (Fin.last n)).control = true := by
  dsimp only
  refine ⟨input_word_polynomial _, fun bits => ?_⟩
  obtain ⟨word, eq, _, side⟩ := counter_side_word_exact bits
  have same : { fixedInput second start transfer accepts code with side := payloadTime bits + 3 } =
      trackInput allowed second (blankStartAcceptEnd .blank .start accepts) (copyAtBottom transfer start)
        code (payloadTime bits) := by
    simp only [fixedInput, trackInput, side_change]
  have decoded := (read_header (fixedInput second start transfer accepts code) word).trans
    (congrArg some ((congrArg (fun k => { fixedInput second start transfer accepts code with side := k }) side).trans same))
  have semantic := (language_from_input decoded).trans (counter_square_payload bits second start transfer accepts code)
  change TilingLanguage (header (fixedInput second start transfer accepts code) ++ (counterSideWord bits).getD []) ↔ _
  rw [eq, Option.getD_some]
  exact semantic

end NPOracle.GridTiling.TapeMachine.BinaryClock.CounterInputTM
