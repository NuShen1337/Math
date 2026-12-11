import Theoretical.Machines.BitOracle.BitInstrumentDeferredModel
import Theoretical.Witness.AdaptiveInstrument

open scoped BigOperators

namespace NPOracle.QuantumQuery.InstrumentBitPlan

variable {E B : Type} [Fintype E] [Fintype B] {a : Nat} {width : Nat → Nat}

private noncomputable def responseFrame (P : InstrumentBitPlan E B a width) (r t : Nat)
    (h : Fin t → E) : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B :=
  if t < r then ((P.batch t h).response_conjugacy).choose else LinearIsometryEquiv.refl ℂ _

private theorem response_frame_query (P : InstrumentBitPlan E B a width) (r t : Nat) (ht : t < r)
    (h : Fin t → E) (i : Fin (a + 1)) (x : EuclideanSpace ℂ B) :
    responseFrame P r t h ((P.batch t h).bitState (thresholdAnswer i) x) =
      phaseState (fun b => batchPhaseWord ((P.batch t h).thresholdCuts b) i)
        (responseFrame P r t h x) := by
  simp only [responseFrame, ite_eq_left ht]
  rw [← funext ((P.batch t h).responsePhase_threshold i)]
  exact ((P.batch t h).response_conjugacy).choose_spec (thresholdAnswer i) x

private noncomputable def framedInstrument (P : InstrumentBitPlan E B a width) (r t : Nat)
    (h : Fin t → E) : FiniteInstrument E B B where
  branch o := (responseFrame P r (t + 1) (Fin.snoc h o)).toLinearEquiv.toLinearMap.comp
    (((P.measure t h).branch o).comp (responseFrame P r t h).symm.toLinearEquiv.toLinearMap)
  complete x := by
    change (∑ o : E, ‖responseFrame P r (t + 1) (Fin.snoc h o)
      ((P.measure t h).branch o ((responseFrame P r t h).symm x))‖ ^ 2) = ‖x‖ ^ 2
    simpa only [LinearIsometryEquiv.norm_map] using
      (P.measure t h).complete ((responseFrame P r t h).symm x)

private noncomputable def phaseForm (P : InstrumentBitPlan E B a width) (r : Nat) :
    InstrumentPhasePlan E B a width where
  initial := responseFrame P r 0 Fin.elim0 P.initial
  initial_unit := ((responseFrame P r 0 Fin.elim0).norm_map P.initial).trans P.initial_unit
  cuts t h := (P.batch t h).thresholdCuts
  bounded t h b := ((P.batch t h).thresholdCuts_length b).le
  measure t h := framedInstrument P r t h
  output := P.output

private theorem phase_form_amplitude {P : InstrumentBitPlan E B a width} {r : Nat}
    (i : Fin (a + 1)) (t : Nat) (ht : t ≤ r) (h : Fin t → E) :
    (phaseForm P r).amplitude i t h = responseFrame P r t h (P.amplitude i t h) := by
  induction t with
  | zero =>
    have he : (Fin.elim0 : Fin 0 → E) = h := funext fun u => Fin.elim0 u
    change responseFrame P r 0 Fin.elim0 P.initial = responseFrame P r 0 h P.initial
    rw [he]
  | succ t ih =>
    let past := Fin.init h
    let e := h (Fin.last t)
    have ht' : t < r := ht
    have hs : Fin.snoc past e = h := Fin.snoc_init_self h
    let before := P.amplitude i t past
    change responseFrame P r (t + 1) (Fin.snoc past e)
      ((P.measure t past).branch e ((responseFrame P r t past).symm
        (phaseState (fun b => batchPhaseWord ((P.batch t past).thresholdCuts b) i)
          ((phaseForm P r).amplitude i t past)))) =
      responseFrame P r (t + 1) h ((P.measure t past).branch e
        ((P.batch t past).bitState (thresholdAnswer i) before))
    rw [ih ht'.le past, ← response_frame_query P r t ht' past i before,
      LinearIsometryEquiv.symm_apply_apply, hs]

private theorem phase_form_final {P : InstrumentBitPlan E B a width} (r : Nat)
    (i : Fin (a + 1)) (event : (Fin r → E) → B → Prop) :
    (phaseForm P r).historyProbability r i event = P.historyProbability r i event := by
  unfold InstrumentPhasePlan.historyProbability historyProbability
  apply Finset.sum_congr rfl
  intro h _
  rw [phase_form_amplitude i r le_rfl h, responseFrame, ite_eq_right (Nat.lt_irrefl _)]
  rfl

/-- A true bit-query protocol with adaptive finite measurements has a
same-width coherent phase realization preserving every history event. -/
theorem defer_bit_measurements_to_phase (P : InstrumentBitPlan E B a width) (r : Nat) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ (Q : OrderedAdversary.PhasePlan D a width) (readout : D → Option ((Fin r → E) × B)),
        ∀ (i : Fin (a + 1)) (event : (Fin r → E) → B → Prop),
          eventProbability (fun d => ∃ z, readout d = some z ∧ event z.1 z.2) (Q.state r i) =
            P.historyProbability r i event := by
  obtain ⟨D, finite, Q, readout, hQ⟩ := (phaseForm P r).defer_measurements r
  exact ⟨D, finite, Q, readout, fun i event => (hQ i event).trans (phase_form_final r i event)⟩

/-- Deferred measurement within the bit model. Both the oracle layout and
instrument may have depended on earlier results, and the compiled plan
has complex-linear free gates and identical bit output probabilities. -/
theorem defer_bit_measurements (P : InstrumentBitPlan E B a width) (r : Nat) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ Q : Plan (Fin (a + 2)) D (stoppedWidth width r),
        (∃ gates : Nat → (EuclideanSpace ℂ D →ₗᵢ[ℂ] EuclideanSpace ℂ D),
          ∀ t x, gates t x = Q.post t x) ∧
        ∀ (i : Fin (a + 1)) (c : Bool),
          eventProbability (fun d => Q.output d = c) (Q.state r (thresholdAnswer i)) =
            P.historyProbability r i (fun h b => P.output r h b = c) := by
  obtain ⟨D, finite, Q, hgate, hQ⟩ := (phaseForm P r).defer_measurements_bit_plan r
  exact ⟨D, finite, Q, hgate, fun i c =>
    (hQ i c).trans (phase_form_final r i (fun h b => P.output r h b = c))⟩

end NPOracle.QuantumQuery.InstrumentBitPlan
