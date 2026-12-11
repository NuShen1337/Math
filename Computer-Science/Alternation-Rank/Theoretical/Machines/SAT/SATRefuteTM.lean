import Theoretical.Machines.SAT.SATRefuteTMModel
import Theoretical.Machines.SAT.SATRefuteLocateTM

namespace NPOracle.SATRefuteTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

noncomputable section

private abbrev RunsIn (G : Generator) (a b : Cfg G) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine G).step a (some b) n)

private theorem one (G : Generator) {a b : Cfg G} (h : (machine G).step a = some b) : RunsIn G a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : RunsIn G a b m) (g : RunsIn G b c n) :
    RunsIn G a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G).step m n a b (some c) first next⟩

private theorem widen (G : Generator) {a b : Cfg G} {m n : Nat} (h : RunsIn G a b m) (le : m ≤ n) :
    RunsIn G a b n := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans le⟩⟩

private theorem mask_inj (G : Generator) : Function.Injective (maskPhase G).slot := by
  intro i j e
  cases i <;> cases j <;> first | rfl | cases e

private theorem locate_inj (G : Generator) : Function.Injective (locatePhase G).slot := by
  intro i j e
  change locateSlot G i = locateSlot G j at e
  cases i <;> cases j <;> first | rfl | cases e

private theorem verify_inj (G : Generator) : Function.Injective (verifyPhase G).slot :=
  fun _ _ => Sum.inl.inj

private def positioned (G : Generator) (word coins answers candidate : List Bool) (coinWidth calls : Nat)
    (mask : FirstSetBitTM.Cfg) : Tapes G :=
  StackPhaseLink.place (maskPhase G) (source G word coins answers candidate coinWidth calls) mask.stk

private theorem masked_ports (G : Generator) (word coins answers candidate : List Bool) (coinWidth calls : Nat)
    (mask : FirstSetBitTM.Cfg) (k : SATWitnessOccurrenceTM.Stack G) :
    positioned G word coins answers candidate coinWidth calls mask (.inl k) =
      SATClaimStepTM.ports G word [] [] candidate k := by
  have outside : ¬∃ b, (maskPhase G).slot b = .inl k := by
    rintro ⟨b,e⟩
    cases b <;> cases e
  have untouched := StackPhaseLink.place_other (maskPhase G) (source G word coins answers candidate coinWidth calls)
    mask.stk _ outside
  exact untouched.trans (congrFun (SATClaimStepTM.occurrence_tapes G word [] [] candidate) k)

private theorem enter_locate (G : Generator) (word coins answers candidate suffix : List Bool) (coinWidth calls index : Nat) :
    let mask := FirstSetBitTM.config none (some true) suffix index
    let keep := positioned G word coins answers candidate coinWidth calls mask
    (machine G).step (StackPhaseLink.image (maskPhase G) (source G word coins answers candidate coinWidth calls) mask) =
      some (StackPhaseLink.image (locatePhase G) keep (SATRefuteLocateTM.start coins answers coinWidth calls index)) := by
  let mask := FirstSetBitTM.config none (some true) suffix index
  let keep := positioned G word coins answers candidate coinWidth calls mask
  let initial := source G word coins answers candidate coinWidth calls
  have same {k : SATRefuteLocateTM.Stack} (ne : k ≠ .index) : keep (.inr (.inl k)) = initial (.inr (.inl k)) := by
    apply StackPhaseLink.place_other
    rintro ⟨b,e⟩
    cases b with
    | false => cases e
    | true => exact ne (Sum.inl.inj (Sum.inr.inj e)).symm
  have tapes : StackPhaseLink.place (locatePhase G) keep (SATRefuteLocateTM.start coins answers coinWidth calls index).stk =
      keep := by
    apply StackPhaseLink.place_agrees _ (locate_inj G)
    · intro k
      have left := masked_ports G word coins answers candidate coinWidth calls mask
      cases k with
      | index => exact StackPhaseLink.place_here (maskPhase G) (mask_inj G) initial mask.stk true
      | random => exact left (SATClaimStepTM.coinTape G)
      | history => exact left (SATClaimStepTM.historyTape G)
      | coins => exact same (k := .coins) (by decide)
      | answers => exact same (k := .answers) (by decide)
      | coinWidth => exact same (k := .coinWidth) (by decide)
      | calls => exact same (k := .calls) (by decide)
      | reversed => exact same (k := .reversed) (by decide)
      | scratch => exact same (k := .scratch) (by decide)
    · exact fun _ _ => rfl
  exact congrArg (fun t => some (⟨some (.inr (.inl .locate)), .inl none,t⟩ : Cfg G)) tapes.symm

private theorem located_ports (G : Generator) (word coins answers candidate : List Bool) (coinWidth calls : Nat)
    (mask : FirstSetBitTM.Cfg) (cs xs random before : List Bool) (left : Nat) (claim : Bool) :
    let keep := positioned G word coins answers candidate coinWidth calls mask
    let found := SATRefuteLocateTM.final cs xs random before left claim
    ∀ k, StackPhaseLink.place (locatePhase G) keep found.stk (.inl k) =
      SATClaimStepTM.ports G word random before candidate k := by
  let keep := positioned G word coins answers candidate coinWidth calls mask
  let found := SATRefuteLocateTM.final cs xs random before left claim
  have get := StackPhaseLink.place_here (locatePhase G) (locate_inj G) keep found.stk
  dsimp only
  intro k
  by_cases hc : k = SATClaimStepTM.coinTape G
  · subst k; exact get .random
  by_cases hh : k = SATClaimStepTM.historyTape G
  · subst k; exact get .history
  have other : ¬∃ j, (locatePhase G).slot j = .inl k := by
    rintro ⟨j,e⟩
    cases j with
    | random => exact hc (Sum.inl.inj e).symm
    | history => exact hh (Sum.inl.inj e).symm
    | _ => cases e
  rw [StackPhaseLink.place_other _ _ _ _ other, masked_ports]
  rcases k with (((k | k) | u) | (k | u))
  · rfl
  · cases k with
    | inl k => cases k <;> rfl
    | inr _ => rfl
  · rfl
  · cases k <;> first | rfl | exact False.elim (hc rfl)
  · exact False.elim (hh rfl)

private theorem enter_verify (G : Generator) (word coins answers candidate : List Bool) (coinWidth calls : Nat)
    (mask : FirstSetBitTM.Cfg) (cs xs random before : List Bool) (left : Nat) :
    let keep := positioned G word coins answers candidate coinWidth calls mask
    let found := SATRefuteLocateTM.final cs xs random before left false
    let work := StackPhaseLink.place (locatePhase G) keep found.stk
    (machine G).step (StackPhaseLink.image (locatePhase G) keep found) =
      some (StackPhaseLink.image (verifyPhase G) work (SATWitnessOccurrenceTM.start G word random before candidate)) := by
  let keep := positioned G word coins answers candidate coinWidth calls mask
  let found := SATRefuteLocateTM.final cs xs random before left false
  let work := StackPhaseLink.place (locatePhase G) keep found.stk
  have tapes : StackPhaseLink.place (verifyPhase G) work (SATWitnessOccurrenceTM.start G word random before candidate).stk =
      work := by
    rw [SATClaimStepTM.occurrence_tapes]
    apply StackPhaseLink.place_agrees _ (verify_inj G)
    · exact located_ports G word coins answers candidate coinWidth calls mask cs xs random before left false
    · exact fun _ _ => rfl
  exact congrArg (fun t => some (⟨some ((verifyPhase G).label (SATWitnessOccurrenceTM.machine G).main),
    .inr (SATWitnessOccurrenceTM.machine G).initialState,t⟩ : Cfg G)) tapes.symm

private def rejected (G : Generator) (t : Tapes G) : Cfg G :=
  ⟨none, .inl none, Function.update t (answerTape G) (false :: t (answerTape G))⟩

private theorem returns_false (G : Generator) (t : Tapes G) (h : t (answerTape G) = []) :
    (rejected G t).stk (answerTape G) = [false] := by
  change Function.update t (answerTape G) (false :: t (answerTape G)) (answerTape G) = _
  rw [Function.update_self, h]

private theorem run_selected (G : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots) (i : Fin s.slots)
      (candidate : Transcript s.witness) (suffix : List Bool),
    let random := AdaptiveSATShiftTM.packed s tapes
    let mask := FirstSetBitTM.config none (some true) suffix i.val
    let initial := source G word random (List.ofFn trace) (List.ofFn candidate) s.coins s.calls
    ∃ c : Cfg G, RunsIn G (StackPhaseLink.image (maskPhase G) initial mask) c
        (SATRefuteLocateTM.timeBound s.copies s.coins s.calls + (occurrenceTime G coins calls).eval word.length + 3) ∧
      c.l = none ∧ c.stk (answerTape G) =
        [!(trace i) && verify s (uniformQuery G coins calls word) tapes i (history trace i) candidate] := by
  dsimp only
  intro tapes trace i candidate suffix
  let s := uniformLayout G coins calls word.length
  let random := AdaptiveSATShiftTM.packed s tapes
  let answers := List.ofFn trace
  let bits := List.ofFn candidate
  let mask := FirstSetBitTM.config none (some true) suffix i.val
  let keep := positioned G word random answers bits s.coins s.calls mask
  let tape := tapeWord (tapes (finProdFinEquiv.symm i).1)
  let before := List.ofFn (repeatedHistory i (history trace i))
  obtain ⟨cs,xs,left,run⟩ := SATRefuteLocateTM.run_index s tapes trace i
  have beginRun := one G (enter_locate G word random answers bits suffix s.coins s.calls i.val)
  have locate := StackPhaseLink.embed_run (locatePhase G) (locate_inj G) (fun _ => rfl) keep
    SATRefuteLocateTM.instructions (instructions G) (fun _ => rfl) run
  have first := follow G beginRun locate
  cases h : trace i with
  | true =>
    rw [h] at first
    let found := SATRefuteLocateTM.final cs xs tape before left true
    let t := StackPhaseLink.place (locatePhase G) keep found.stk
    have stop : (machine G).step (StackPhaseLink.image (locatePhase G) keep found) = some (rejected G t) := rfl
    have empty : t (answerTape G) = [] :=
      located_ports G word random answers bits s.coins s.calls mask cs xs tape before left true (.inl (.inr ()))
    refine ⟨rejected G t, widen G (follow G first (one G stop)) (by dsimp only [s]; omega), rfl, ?_⟩
    exact returns_false G t empty
  | false =>
    rw [h] at first
    let found := SATRefuteLocateTM.final cs xs tape before left false
    let t := StackPhaseLink.place (locatePhase G) keep found.stk
    let value := verify s (uniformQuery G coins calls word) tapes i (history trace i) candidate
    have entered := one G (enter_verify G word random answers bits s.coins s.calls mask cs xs tape before left)
    have verifyRun := StackPhaseLink.embed_run (verifyPhase G) (verify_inj G) (fun _ => rfl) t
      (SATWitnessOccurrenceTM.instructions G) (instructions G) (fun _ => rfl)
      (run_uniform_occurrence G coins calls word tapes i (history trace i) candidate)
    let out := StackPhaseLink.place (verifyPhase G) t (SATWitnessOccurrenceTM.final G value).stk
    let last : Cfg G := ⟨none, .inl none, out⟩
    have stop : (machine G).step (StackPhaseLink.image (verifyPhase G) t (SATWitnessOccurrenceTM.final G value)) =
        some last := rfl
    have full := follow G (follow G (follow G first entered) verifyRun) (one G stop)
    refine ⟨last, widen G full (by dsimp only [s]; omega), rfl, ?_⟩
    have bit : out (answerTape G) = [value] :=
      StackPhaseLink.place_here (verifyPhase G) (verify_inj G) t (SATWitnessOccurrenceTM.final G value).stk (.inl (.inr ()))
    simpa only [Bool.not_false, Bool.true_and] using bit

open Polynomial in
private theorem eval_refuteTime (G : Generator) (coins calls : Polynomial Nat) (length : Nat) :
    let s := uniformLayout G coins calls length
    (refuteTime G coins calls).eval length = FirstSetBitTM.timeBound s.slots +
      (SATRefuteLocateTM.timeBound s.copies s.coins s.calls + (occurrenceTime G coins calls).eval length + 3) := by
  simp only [refuteTime, eval_add, eval_mul, eval_C, FirstSetBitTM.timeBound, SATRefuteLocateTM.timeBound,
    SATRefuteLocateTM.rowTime, Layout.slots, Layout.copies, Layout.half, uniformLayout]
  ring

/-- The last block may challenge a NO with a single witness. The first
set bit selects the query. An empty mask or a YES claim returns false.
All other cases run the actual generated SAT check on the local prefix. -/
theorem run_refutation (G : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace mask : Transcript s.slots) (candidate : Transcript s.witness),
    let result := match selected mask with
      | none => false
      | some i => !(trace i) && verify s (uniformQuery G coins calls word) tapes i (history trace i) candidate
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step
        (start G word (AdaptiveSATShiftTM.packed s tapes) (List.ofFn trace) (List.ofFn mask)
          (List.ofFn candidate) s.coins s.calls)
        (some c) ((refuteTime G coins calls).eval word.length)) ∧
      c.l = none ∧ c.stk (answerTape G) = [result] := by
  dsimp only
  intro tapes trace mask candidate
  let s := uniformLayout G coins calls word.length
  let random := AdaptiveSATShiftTM.packed s tapes
  let init := source G word random (List.ofFn trace) (List.ofFn candidate) s.coins s.calls
  have front := StackPhaseLink.embed_run (maskPhase G) (mask_inj G) (fun _ => rfl) init
    FirstSetBitTM.instructions (instructions G) (fun _ => rfl) (FirstSetBitTM.run_mask (List.ofFn mask))
  rw [List.length_ofFn, FirstSetBitTM.final, AdaptiveSATRowSelect.mask_index] at front
  rw [eval_refuteTime]
  cases h : selected mask with
  | none =>
    rw [h] at front
    let empty := FirstSetBitTM.config none none [] 0
    let work := positioned G word random (List.ofFn trace) (List.ofFn candidate) s.coins s.calls empty
    have clear : work (answerTape G) = [] :=
      masked_ports G word random (List.ofFn trace) (List.ofFn candidate) s.coins s.calls empty (.inl (.inr ()))
    have stop : (machine G).step (StackPhaseLink.image (maskPhase G) init empty) = some (rejected G work) := rfl
    exact ⟨_, widen G (follow G front (one G stop)) (by omega), rfl, returns_false G work clear⟩
  | some i =>
    rw [h] at front
    obtain ⟨c, run, halt, bit⟩ := run_selected G coins calls word tapes trace i candidate ((List.ofFn mask).drop (i.val + 1))
    exact ⟨c, follow G front run, halt, bit⟩

end

end NPOracle.SATRefuteTM
