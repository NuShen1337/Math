import Theoretical.Quantum.VariableInstrumentBudgetModel
import Theoretical.Machines.BitOracle.BitInstrumentDeferred
import Theoretical.Quantum.QuantumIntervals

open scoped BigOperators

namespace NPOracle.QuantumQuery.VariableInstrumentBitPlan

variable {E B : Type} [Fintype E] [Fintype B] {a : Nat}

private theorem width_le_path_budget [Nonempty E] (P : VariableInstrumentBitPlan E B a)
    {r m : Nat} (hbudget : ∀ h : Fin r → E, P.pathBudget h ≤ m)
    (t : Nat) (ht : t < r) (past : Fin t → E) : P.width t past ≤ m := by
  classical
  let h (j : Fin r) := if hj : j.val < t then past ⟨j.val, hj⟩ else Classical.choice ‹Nonempty E›
  have he : (fun j : Fin t => h (j.castLE ht.le)) = past := by
    funext j
    simp [h, Fin.val_castLE, j.isLt]
  have hsingle := Finset.single_le_sum (f := fun t : Fin r =>
      P.width t.val (fun j => h (j.castLE t.isLt.le)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨t, ht⟩ : Fin r))
  change P.width t (fun j => h (j.castLE ht.le)) ≤ P.pathBudget h at hsingle
  rw [he] at hsingle
  exact hsingle.trans (hbudget h)

private noncomputable def frame (P : VariableInstrumentBitPlan E B a) (r t : Nat)
    (h : Fin t → E) : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B :=
  if t < r then ((P.batch t h).response_conjugacy).choose else LinearIsometryEquiv.refl ℂ _

private theorem frame_query (P : VariableInstrumentBitPlan E B a) (r t : Nat) (ht : t < r)
    (h : Fin t → E) (i : Fin (a + 1)) (x : EuclideanSpace ℂ B) :
    frame P r t h ((P.batch t h).bitState (thresholdAnswer i) x) =
      phaseState (fun b => batchPhaseWord ((P.batch t h).thresholdCuts b) i)
        (frame P r t h x) := by
  simp only [frame, ite_eq_left ht]
  rw [← funext ((P.batch t h).responsePhase_threshold i)]
  exact ((P.batch t h).response_conjugacy).choose_spec (thresholdAnswer i) x

private noncomputable def framedMeasure (P : VariableInstrumentBitPlan E B a) (r t : Nat)
    (h : Fin t → E) : FiniteInstrument E B B where
  branch o := (frame P r (t + 1) (Fin.snoc h o)).toLinearEquiv.toLinearMap.comp
    (((P.measure t h).branch o).comp (frame P r t h).symm.toLinearEquiv.toLinearMap)
  complete x := by
    change (∑ o : E, ‖frame P r (t + 1) (Fin.snoc h o)
      ((P.measure t h).branch o ((frame P r t h).symm x))‖ ^ 2) = ‖x‖ ^ 2
    simpa only [LinearIsometryEquiv.norm_map] using (P.measure t h).complete ((frame P r t h).symm x)

private noncomputable def paddedPhase (P : VariableInstrumentBitPlan E B a)
    (r m : Nat) (hw : ∀ t < r, ∀ h, P.width t h ≤ m) : InstrumentPhasePlan E B a (fun _ => m) where
  initial := frame P r 0 Fin.elim0 P.initial
  initial_unit := ((frame P r 0 Fin.elim0).norm_map P.initial).trans P.initial_unit
  cuts t h b := if t < r then (P.batch t h).thresholdCuts b else []
  bounded t h b := by
    by_cases ht : t < r
    · simpa only [ite_eq_left ht, (P.batch t h).thresholdCuts_length b] using hw t ht h
    · simp [ht]
  measure t h := framedMeasure P r t h
  output := P.output

private theorem padded_phase_amplitude {P : VariableInstrumentBitPlan E B a} {r m : Nat}
    (hw : ∀ t < r, ∀ h, P.width t h ≤ m)
    (i : Fin (a + 1)) (t : Nat) (ht : t ≤ r) (h : Fin t → E) :
    (paddedPhase P r m hw).amplitude i t h = frame P r t h (P.amplitude i t h) := by
  induction t with
  | zero =>
    have he : (Fin.elim0 : Fin 0 → E) = h := funext fun u => Fin.elim0 u
    change frame P r 0 Fin.elim0 P.initial = frame P r 0 h P.initial
    rw [he]
  | succ t ih =>
    let past := Fin.init h
    let o := h (Fin.last t)
    have ht' : t < r := ht
    have hs : Fin.snoc past o = h := Fin.snoc_init_self h
    let before := P.amplitude i t past
    change frame P r (t + 1) (Fin.snoc past o)
      ((P.measure t past).branch o ((frame P r t past).symm
        (phaseState (fun b => batchPhaseWord (if t < r then (P.batch t past).thresholdCuts b else []) i)
          ((paddedPhase P r m hw).amplitude i t past)))) =
      frame P r (t + 1) h ((P.measure t past).branch o ((P.batch t past).bitState (thresholdAnswer i) before))
    simp only [ite_eq_left ht']
    rw [ih ht'.le past, ← frame_query P r t ht' past i before,
      LinearIsometryEquiv.symm_apply_apply, hs]

/-- A path budget m and at most r measurement checkpoints give a coherent
simulation with r batches of width m, preserving all output probabilities. -/
theorem defer_with_path_budget [Nonempty E] (P : VariableInstrumentBitPlan E B a) (r m : Nat)
    (hbudget : ∀ h : Fin r → E, P.pathBudget h ≤ m) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ Q : Plan (Fin (a + 2)) D (stoppedWidth (fun _ => m) r),
        (∃ gates : Nat → (EuclideanSpace ℂ D →ₗᵢ[ℂ] EuclideanSpace ℂ D),
          ∀ t x, gates t x = Q.post t x) ∧
        ∀ (i : Fin (a + 1)) (c : Bool),
          eventProbability (fun d => Q.output d = c) (Q.state r (thresholdAnswer i)) =
            P.historyProbability r i (fun h b => P.output r h b = c) := by
  let hw := width_le_path_budget P hbudget
  obtain ⟨D, finite, Q, hgate, hQ⟩ := (paddedPhase P r m hw).defer_measurements_bit_plan r
  refine ⟨D, finite, Q, hgate, fun i c => ?_⟩
  rw [hQ i c]
  unfold InstrumentPhasePlan.historyProbability historyProbability
  apply Finset.sum_congr rfl
  intro h _
  rw [padded_phase_amplitude hw i r le_rfl h, frame, ite_eq_right (Nat.lt_irrefl _)]
  rfl

/-- The padded interval lower bound applies even when the original batch
widths are chosen adaptively from measured outcomes. -/
theorem interval_lower_of_path_budget [Nonempty E] (P : VariableInstrumentBitPlan E B a)
    {r m : Nat} (hr : 0 < r) {γ : ℝ} (hγ : 0 < γ)
    (hbudget : ∀ h : Fin r → E, P.pathBudget h ≤ m)
    (hs : ∀ i : Fin (a + 1), 1 / 2 + γ ≤ P.historyProbability r i
      (fun h b => P.output r h b = parityLabel i)) :
    a + 1 < 2 * intervalParts r m γ ^ r := by
  obtain ⟨D, finite, Q, _, hQ⟩ := defer_with_path_budget P r m hbudget
  have h : Achieves (thresholdAnswer (a := a)) parityLabel (stoppedWidth (fun _ => m) r) r (1 / 2 + γ) :=
    ⟨D, finite, Q, fun i => by rw [hQ i _]; exact hs i⟩
  have hlo := fixed_round_interval_lower hγ hr h
  have he : (∏ t ∈ Finset.range r, intervalParts r (stoppedWidth (fun _ => m) r t) γ) =
      intervalParts r m γ ^ r := by
    calc
      _ = ∏ _ ∈ Finset.range r, intervalParts r m γ := Finset.prod_congr rfl fun t ht => by
        simp [stoppedWidth, Finset.mem_range.mp ht]
      _ = _ := by simp
  rwa [he] at hlo

end NPOracle.QuantumQuery.VariableInstrumentBitPlan
