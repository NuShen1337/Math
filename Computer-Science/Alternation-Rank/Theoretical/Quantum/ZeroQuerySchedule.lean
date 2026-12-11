import Theoretical.Quantum.ZeroQueryScheduleModel
import Theoretical.Quantum.OrderedBitGramSDP

namespace NPOracle.QuantumQuery

open OrderedAdversary OrderedGramSDP

noncomputable section

variable {B : Type} [Fintype B] {a : Nat}

private structure PhaseStep (B : Type) [Fintype B] (a : Nat) where
  width : Nat
  cuts : B → List (ThresholdPhase a)
  bounded : ∀ b, (cuts b).length ≤ width
  post : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B

private def PhaseStep.apply (s : PhaseStep B a) (i : Fin (a + 1)) (x : EuclideanSpace ℂ B) :
    EuclideanSpace ℂ B :=
  s.post (phaseState (fun b => batchPhaseWord (s.cuts b) i) x)

private theorem PhaseStep.apply_of_zero (s : PhaseStep B a) (h : s.width = 0)
    (i : Fin (a + 1)) (x : EuclideanSpace ℂ B) : s.apply i x = s.post x := by
  have hcuts (b : B) : s.cuts b = [] :=
    List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h ▸ s.bounded b))
  have hz : phaseState (fun b => batchPhaseWord (s.cuts b) i) x = x := by
    apply PiLp.ext
    intro b
    simp [phaseState, hcuts, batchPhaseWord]
  exact congrArg s.post hz

private def idleStep : PhaseStep B a := ⟨0, fun _ => [], by simp, LinearIsometry.id⟩

private def runSteps (xs : List (PhaseStep B a)) (i : Fin (a + 1)) (x : EuclideanSpace ℂ B) :
    EuclideanSpace ℂ B :=
  xs.foldl (fun y step => step.apply i y) x

private def compactSteps : List (PhaseStep B a) →
    (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B) × List (PhaseStep B a)
  | [] => (LinearIsometry.id, [])
  | s :: xs =>
    let rest := compactSteps xs
    if s.width = 0 then (rest.1.comp s.post, rest.2)
    else (LinearIsometry.id, { s with post := rest.1.comp s.post } :: rest.2)

private theorem compact_steps_widths (xs : List (PhaseStep B a)) :
    (compactSteps xs).2.map PhaseStep.width = (xs.map PhaseStep.width).filter (· != 0) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    by_cases h : s.width = 0 <;> simp [compactSteps, h, ih]

private theorem compact_steps_exec (xs : List (PhaseStep B a)) (i : Fin (a + 1))
    (x : EuclideanSpace ℂ B) :
    runSteps (compactSteps xs).2 i ((compactSteps xs).1 x) = runSteps xs i x := by
  induction xs generalizing x with
  | nil => rfl
  | cons s xs ih =>
    by_cases h : s.width = 0
    · rw [compactSteps, ite_eq_left h]
      change runSteps (compactSteps xs).2 i ((compactSteps xs).1 (s.post x)) =
        runSteps xs i (s.apply i x)
      rw [s.apply_of_zero h]
      exact ih (s.post x)
    · rw [compactSteps, ite_eq_right h]
      exact ih (s.apply i x)

private def inflateSteps : List Nat → List (PhaseStep B a) → List (PhaseStep B a)
  | [], _ => []
  | k :: rest, xs =>
    if k = 0 then idleStep :: inflateSteps rest xs
    else match xs with
      | [] => []
      | s :: xs => s :: inflateSteps rest xs

private theorem inflate_steps_spec (ws : List Nat) (xs : List (PhaseStep B a))
    (h : xs.map PhaseStep.width = ws.filter (· != 0)) :
    (inflateSteps ws xs).map PhaseStep.width = ws ∧
    ∀ i x, runSteps (inflateSteps ws xs) i x = runSteps xs i x := by
  induction ws generalizing xs with
  | nil =>
    have hx : xs = [] := List.map_eq_nil_iff.mp h
    subst xs
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons k ws ih =>
    by_cases hk : k = 0
    · subst k
      have hh : xs.map PhaseStep.width = ws.filter (· != 0) := by simpa using h
      obtain ⟨hw, he⟩ := ih xs hh
      refine ⟨by simp [inflateSteps, idleStep, hw], fun i x => ?_⟩
      have hi : (idleStep (B := B) (a := a)).apply i x = x :=
        idleStep.apply_of_zero rfl i x
      simpa only [inflateSteps, ite_eq_left rfl, ite_true, runSteps, List.foldl_cons, hi] using he i x
    · cases xs with
      | nil => simp [hk] at h
      | cons s xs =>
        have hh : s.width = k ∧ xs.map PhaseStep.width = ws.filter (· != 0) := by simpa [hk] using h
        obtain ⟨hw, he⟩ := ih xs hh.2
        exact ⟨by simp [inflateSteps, hk, hw, hh.1], fun i x => by
          simpa [inflateSteps, hk, runSteps] using he i (s.apply i x)⟩

private def phaseStepOf {width : Nat → Nat} (P : PhasePlan B a width) (t : Nat) : PhaseStep B a :=
  ⟨width t, P.cuts t, P.bounded t, P.post t⟩

private theorem run_steps_of_plan {width : Nat → Nat} (P : PhasePlan B a width)
    (r : Nat) (i : Fin (a + 1)) :
    runSteps (List.ofFn fun t : Fin r => phaseStepOf P t.val) i P.initial = P.state r i := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ_last]
    change runSteps ((List.ofFn fun t : Fin r => phaseStepOf P t.val) ++
      [phaseStepOf P r]) i P.initial = _
    simp only [runSteps, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h := ih
    unfold runSteps at h
    rw [h]
    rfl

private def stepAt (xs : List (PhaseStep B a)) (t : Nat) : PhaseStep B a :=
  xs[t]?.getD idleStep

private theorem step_at_width (xs : List (PhaseStep B a)) (t : Nat) :
    (stepAt xs t).width = widthFromList (xs.map PhaseStep.width) t := by
  simp only [stepAt, widthFromList, List.getElem?_map]
  cases xs[t]? <;> rfl

private def planFromSteps (xs : List (PhaseStep B a)) (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1) :
    PhasePlan B a (widthFromList (xs.map PhaseStep.width)) where
  initial := x
  unit_initial := hx
  cuts t := (stepAt xs t).cuts
  bounded t b := step_at_width xs t ▸ (stepAt xs t).bounded b
  post t := (stepAt xs t).post

private theorem plan_from_steps_exec (xs : List (PhaseStep B a)) (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1)
    (i : Fin (a + 1)) : (planFromSteps xs x hx).state xs.length i = runSteps xs i x := by
  rw [← run_steps_of_plan]
  congr 1
  have hsets : (fun t : Fin xs.length => phaseStepOf (planFromSteps xs x hx) t.val) =
      (fun t : Fin xs.length => xs[t.val]) := by
    funext t
    have hstep : stepAt xs t.val = xs[t.val] := by simp [stepAt]
    change phaseStepOf (planFromSteps xs x hx) t.val = _
    rw [← hstep]
    have hw := step_at_width xs t.val
    cases h : stepAt xs t.val
    simp only [h] at hw ⊢
    cases hw
    simp [phaseStepOf, planFromSteps, h]
  rw [hsets, List.ofFn_getElem]

private theorem original_widths_map {width : Nat → Nat} (P : PhasePlan B a width) (r : Nat) :
    (List.ofFn (fun t : Fin r => phaseStepOf P t.val)).map PhaseStep.width =
      List.ofFn (fun t : Fin r => width t.val) := by
  rw [List.map_ofFn]
  rfl

/-- Inserting or deleting a batch with zero queries leaves the achievable
success guarantees unchanged. The free isometries are absorbed into the
initialization or the preceding nonempty batch. -/
theorem phase_achieves_compress_empty {a r : Nat} {width : Nat → Nat} {p : ℝ} :
    PhaseAchieves a width r p ↔
      PhaseAchieves a (widthFromList (positiveWidths width r)) (positiveWidths width r).length p := by
  let original := List.ofFn (fun t : Fin r => width t.val)
  let compact := positiveWidths width r
  constructor
  · rintro ⟨B, fB, P, out, hP⟩
    let _ : Fintype B := fB
    let steps := List.ofFn (fun t : Fin r => phaseStepOf P t.val)
    let kept := (compactSteps steps).2
    let start := (compactSteps steps).1 P.initial
    have hstart : ‖start‖ = 1 := ((compactSteps steps).1.norm_map _).trans P.unit_initial
    have hw : kept.map PhaseStep.width = compact := by
      rw [show kept = (compactSteps steps).2 from rfl, compact_steps_widths, original_widths_map]
      rfl
    have hlen : kept.length = compact.length := (List.length_map _).symm.trans (congrArg List.length hw)
    have hplan : PhaseAchieves a (widthFromList (kept.map PhaseStep.width)) kept.length p :=
      ⟨B, fB, planFromSteps kept start hstart, out, fun i => by
        rw [plan_from_steps_exec, show runSteps kept i start = _ from compact_steps_exec steps i P.initial,
          run_steps_of_plan]
        exact hP i⟩
    rwa [hw, hlen] at hplan
  · rintro ⟨B, fB, P, out, hP⟩
    let _ : Fintype B := fB
    let steps := List.ofFn (fun t : Fin compact.length => phaseStepOf P t.val)
    have hw : steps.map PhaseStep.width = original.filter (· != 0) := by
      rw [original_widths_map]
      change List.ofFn (fun t : Fin compact.length => widthFromList compact t.val) = compact
      simp [widthFromList]
    obtain ⟨hwidth, hexec⟩ := inflate_steps_spec original steps hw
    let full := inflateSteps original steps
    have hlen : full.length = r := by
      simpa [full, original] using congrArg List.length hwidth
    have hfull : PhaseAchieves a (widthFromList (full.map PhaseStep.width)) full.length p :=
      ⟨B, fB, planFromSteps full P.initial P.unit_initial, out, fun i => by
        rw [plan_from_steps_exec, hexec, run_steps_of_plan]
        exact hP i⟩
    rw [hlen, hwidth] at hfull
    apply phase_achieves_schedule_mono (left := widthFromList original) _ hfull
    intro t ht
    simp [widthFromList, original, ht]

theorem linear_bit_achieves_compress_empty {a r : Nat} {width : Nat → Nat} {p : ℝ} :
    LinearBitAchieves a width r p ↔
      LinearBitAchieves a (widthFromList (positiveWidths width r)) (positiveWidths width r).length p :=
  phase_achieves_iff_linear_bit.symm.trans
    (phase_achieves_compress_empty.trans phase_achieves_iff_linear_bit)

end

end NPOracle.QuantumQuery
