import Theoretical.Witness.AdaptiveInstrumentModel
import Theoretical.Quantum.PhasePlanBit

open scoped BigOperators

namespace NPOracle.QuantumQuery

open OrderedAdversary

namespace FiniteInstrument

variable {E B C : Type} [Fintype E] [Fintype B] [Fintype C]

/-- The measured outcome can be retained as an orthogonal register in an isometry. -/
def dilation (M : FiniteInstrument E B C) :
    EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ (E × C) where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 fun z => M.branch z.1 x z.2
      map_add' := by intro x y; apply PiLp.ext; rintro ⟨e, c⟩; simp
      map_smul' := by intro z x; apply PiLp.ext; rintro ⟨e, c⟩; simp }
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (fun z : E × C => M.branch z.1 x z.2)‖ ^ 2 = ‖x‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simpa only [← EuclideanSpace.norm_sq_eq] using M.complete x

theorem dilation_event (M : FiniteInstrument E B C) (x : EuclideanSpace ℂ B)
    (event : E → C → Prop) :
    eventProbability (fun z => event z.1 z.2) (M.dilation x) =
      ∑ e, eventProbability (event e) (M.branch e x) := by
  unfold eventProbability
  rw [Fintype.sum_prod_type]
  rfl

end FiniteInstrument

namespace InstrumentPhasePlan

variable {E B : Type} [Fintype E] [Fintype B] {a : Nat} {width : Nat → Nat}

private abbrev HistoryBasis (E B : Type) (t : Nat) := (Fin t → E) × B

private def historySlice {t : Nat} (x : EuclideanSpace ℂ (HistoryBasis E B t))
    (h : Fin t → E) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun b => x (h, b)

private def historyVector (P : InstrumentPhasePlan E B a width) (t : Nat) (i : Fin (a + 1)) :
    EuclideanSpace ℂ (HistoryBasis E B t) :=
  WithLp.toLp 2 fun z => P.amplitude i t z.1 z.2

private def applyBranches (P : InstrumentPhasePlan E B a width) (t : Nat)
    (x : EuclideanSpace ℂ (HistoryBasis E B t)) : EuclideanSpace ℂ (HistoryBasis E B (t + 1)) :=
  WithLp.toLp 2 fun z =>
    ((P.measure t (Fin.init z.1)).branch (z.1 (Fin.last t)) (historySlice x (Fin.init z.1))) z.2

private theorem sum_outcome_history {C : Type} [AddCommMonoid C] {t : Nat}
    (f : (Fin (t + 1) → E) → C) :
    (∑ h, f h) = ∑ h : Fin t → E, ∑ o : E, f (Fin.snoc h o) := by
  let e := Fin.snocEquiv (fun _ : Fin (t + 1) => E)
  calc
    _ = ∑ z : E × (Fin t → E), f (e z) := (Equiv.sum_comp e f).symm
    _ = ∑ o : E, ∑ h : Fin t → E, f (Fin.snoc h o) := Fintype.sum_prod_type _
    _ = _ := Finset.sum_comm

private theorem apply_branches_norm (P : InstrumentPhasePlan E B a width) (t : Nat)
    (x : EuclideanSpace ℂ (HistoryBasis E B t)) : ‖applyBranches P t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  let f (h : Fin (t + 1) → E) := ∑ b : B, ‖applyBranches P t x (h, b)‖ ^ 2
  have hleft : ‖applyBranches P t x‖ ^ 2 = ∑ h, f h :=
    (EuclideanSpace.norm_sq_eq _).trans (Fintype.sum_prod_type _)
  have hright : ‖x‖ ^ 2 = ∑ h : Fin t → E, ‖historySlice x h‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_prod_type _
  rw [hleft, sum_outcome_history f, hright]
  apply Finset.sum_congr rfl
  intro h _
  have hf (o : E) : f (Fin.snoc h o) = ‖(P.measure t h).branch o (historySlice x h)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro b _
    simp [applyBranches, Fin.init_snoc, Fin.snoc_last]
  simp only [hf]
  exact (P.measure t h).complete (historySlice x h)

private def branchGate (P : InstrumentPhasePlan E B a width) (t : Nat) :
    EuclideanSpace ℂ (HistoryBasis E B t) →ₗᵢ[ℂ] EuclideanSpace ℂ (HistoryBasis E B (t + 1)) where
  toLinearMap :=
    { toFun := applyBranches P t
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ⟨h, b⟩
        change (P.measure t (Fin.init h)).branch (h (Fin.last t))
          (historySlice x (Fin.init h) + historySlice y (Fin.init h)) b = _
        simp [applyBranches]
      map_smul' := by
        intro z x
        apply PiLp.ext
        rintro ⟨h, b⟩
        change (P.measure t (Fin.init h)).branch (h (Fin.last t))
          (z • historySlice x (Fin.init h)) b = _
        simp [applyBranches] }
  norm_map' := apply_branches_norm P t

private def historySign (P : InstrumentPhasePlan E B a width) (t : Nat) (i : Fin (a + 1))
    (z : HistoryBasis E B t) : Bool :=
  batchPhaseWord (P.cuts t z.1 z.2) i

private theorem history_query_step (P : InstrumentPhasePlan E B a width) (t : Nat) (i : Fin (a + 1)) :
    branchGate P t (phaseState (historySign P t i) (historyVector P t i)) =
      historyVector P (t + 1) i := by
  apply PiLp.ext
  rintro ⟨h, b⟩
  rfl

private abbrev StageBasis (E B : Type) (r : Nat) :=
  Σ t : Fin (r + 1), HistoryBasis E B t.val

private def atStage {r : Nat} {C : Type} (t : Fin (r + 1))
    (f : HistoryBasis E B t.val → C) (fallback : C) (z : StageBasis E B r) : C :=
  if h : z.1 = t then f (h ▸ z.2) else fallback

omit [Fintype E] [Fintype B] in
private theorem at_stage_selected {r : Nat} {C : Type} (t : Fin (r + 1))
    (f : HistoryBasis E B t.val → C) (fallback : C) (z : HistoryBasis E B t.val) :
    atStage t f fallback ⟨t, z⟩ = f z := by
  simp [atStage]

private def packStage {r : Nat} (t : Fin (r + 1)) (x : EuclideanSpace ℂ (HistoryBasis E B t.val)) :
    EuclideanSpace ℂ (StageBasis E B r) :=
  WithLp.toLp 2 (atStage t (fun z => x z) 0)

private theorem pack_stage_inner {r : Nat} (t : Fin (r + 1))
    (x y : EuclideanSpace ℂ (HistoryBasis E B t.val)) :
    inner ℂ (packStage t x) (packStage t y) = inner ℂ x y := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single t]
  · simp [packStage, at_stage_selected]
  · intro s _ hs
    simp [packStage, atStage, hs]
  · simp

omit [Fintype E] [Fintype B] in
private theorem pack_stage_phase {r : Nat} (t : Fin (r + 1))
    (x : EuclideanSpace ℂ (HistoryBasis E B t.val)) (f : StageBasis E B r → Bool)
    (g : HistoryBasis E B t.val → Bool) (h : ∀ z, f ⟨t, z⟩ = g z) :
    phaseState f (packStage t x) = packStage t (phaseState g x) := by
  apply PiLp.ext
  rintro ⟨s, z⟩
  by_cases hs : s = t
  · subst s
    change (if f ⟨t, z⟩ then -(atStage t (fun z => x z) 0 ⟨t, z⟩)
      else atStage t (fun z => x z) 0 ⟨t, z⟩) = _
    rw [h]
    simp [packStage, at_stage_selected, phaseState]
  · simp [phaseState, packStage, atStage, hs]

private theorem pack_stage_event {r : Nat} (t : Fin (r + 1))
    (x : EuclideanSpace ℂ (HistoryBasis E B t.val)) (event : StageBasis E B r → Prop) :
    eventProbability event (packStage t x) = eventProbability (fun z => event ⟨t, z⟩) x := by
  classical
  unfold eventProbability
  rw [Fintype.sum_sigma, Finset.sum_eq_single t]
  · simp [packStage, at_stage_selected]
  · intro s _ hs
    simp [packStage, atStage, hs]
  · simp

private theorem history_vector_unit (P : InstrumentPhasePlan E B a width) (i : Fin (a + 1)) :
    ‖historyVector P 0 i‖ = 1 := by
  have : Unique (Fin 0 → E) :=
    ⟨⟨fun u => Fin.elim0 u⟩, fun _ => funext fun u => Fin.elim0 u⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_unique]
  change ∑ b : B, ‖P.initial b‖ ^ 2 = (1 : ℝ) ^ 2
  rw [← EuclideanSpace.norm_sq_eq, P.initial_unit]

private def stageCuts (P : InstrumentPhasePlan E B a width) (r : Nat)
    (t : Nat) (z : StageBasis E B r) : List (ThresholdPhase a) :=
  if ht : t ≤ r then
    atStage ⟨t, Nat.lt_succ_of_le ht⟩ (fun z => P.cuts t z.1 z.2) [] z
  else []

private theorem stage_cuts_bound (P : InstrumentPhasePlan E B a width) (r t : Nat)
    (z : StageBasis E B r) :
    (stageCuts P r t z).length ≤ width t := by
  by_cases ht : t ≤ r
  · rw [stageCuts, dite_eq_left ht, atStage]
    split
    · exact P.bounded t _ _
    · simp
  · simp [stageCuts, ht]

private theorem stage_cuts_selected (P : InstrumentPhasePlan E B a width) {r : Nat}
    (t : Fin r) (z : HistoryBasis E B t.val) (i : Fin (a + 1)) :
    batchPhaseWord (stageCuts P r t.val ⟨t.castSucc, z⟩) i = historySign P t.val i z := by
  have ht : t.val ≤ r := t.isLt.le
  rw [stageCuts, dite_eq_left ht]
  change batchPhaseWord (atStage t.castSucc _ [] ⟨t.castSucc, z⟩) i = _
  rw [at_stage_selected]
  rfl

private theorem deferred_plan (P : InstrumentPhasePlan E B a width) (r : Nat) :
    ∃ Q : PhasePlan (StageBasis E B r) a width,
      ∀ i : Fin (a + 1), Q.state r i = packStage (Fin.last r) (historyVector P r i) := by
  classical
  let stage (t : Fin (r + 1)) (i : Fin (a + 1)) := packStage t (historyVector P t.val i)
  let query (t : Fin r) (i : Fin (a + 1)) :=
    phaseState (fun z => batchPhaseWord (stageCuts P r t.val z) i) (stage t.castSucc i)
  have hquery (t : Fin r) (i : Fin (a + 1)) :
      query t i = packStage t.castSucc (phaseState (historySign P t.val i) (historyVector P t.val i)) :=
    pack_stage_phase _ _ _ _ (fun z => stage_cuts_selected P t z i)
  have hgates (t : Fin r) :
      ∃ gate : EuclideanSpace ℂ (StageBasis E B r) →ₗᵢ[ℂ] EuclideanSpace ℂ (StageBasis E B r),
        ∀ i, gate (query t i) = stage t.succ i := by
    apply exists_isometry_of_equal_gram
    apply Matrix.ext
    intro i j
    change inner ℂ (query t i) (query t j) = inner ℂ (stage t.succ i) (stage t.succ j)
    rw [hquery, hquery, pack_stage_inner]
    change _ = inner ℂ (packStage t.succ (historyVector P (t.val + 1) i))
      (packStage t.succ (historyVector P (t.val + 1) j))
    rw [pack_stage_inner, ← history_query_step P t.val i, ← history_query_step P t.val j,
      (branchGate P t.val).inner_map_map]
  let gate (t : Nat) := if h : t < r then (hgates ⟨t, h⟩).choose else LinearIsometry.id
  let Q : PhasePlan (StageBasis E B r) a width :=
    { initial := stage 0 0
      unit_initial := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        calc
          _ = RCLike.re (inner ℂ (stage 0 0) (stage 0 0)) :=
            (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
          _ = RCLike.re (inner ℂ (historyVector P 0 0) (historyVector P 0 0)) :=
            congrArg (RCLike.re : ℂ → ℝ) (pack_stage_inner (0 : Fin (r + 1))
              (historyVector P 0 0) (historyVector P 0 0))
          _ = ‖historyVector P 0 0‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
          _ = _ := congrArg (fun x : ℝ => x ^ 2) (history_vector_unit P 0)
      cuts := stageCuts P r
      bounded := stage_cuts_bound P r
      post := gate }
  have hstate (t : Fin (r + 1)) (i : Fin (a + 1)) : Q.state t.val i = stage t i := by
    induction t using Fin.induction with
    | zero => rfl
    | succ t ih =>
      change Q.state t.val i = stage t.castSucc i at ih
      change gate t.val
        (phaseState (fun z => batchPhaseWord (stageCuts P r t.val z) i) (Q.state t.val i)) =
        stage t.succ i
      rw [ih]
      change (if ht : t.val < r then (hgates ⟨t.val, ht⟩).choose else LinearIsometry.id)
        (query t i) = _
      rw [dite_eq_left t.isLt]
      exact (hgates t).choose_spec i
  exact ⟨Q, fun i => hstate (Fin.last r) i⟩

/-- All intermediate measurements can be delayed while preserving joint
probabilities of the recorded history and terminal basis label.
Each round's addresses and instrument may read its entire prior history. -/
theorem defer_measurements (P : InstrumentPhasePlan E B a width) (r : Nat) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ (Q : PhasePlan D a width) (readout : D → Option ((Fin r → E) × B)),
        ∀ (i : Fin (a + 1)) (event : (Fin r → E) → B → Prop),
          eventProbability (fun d => ∃ z, readout d = some z ∧ event z.1 z.2) (Q.state r i) =
            P.historyProbability r i event := by
  classical
  obtain ⟨Q, hQ⟩ := deferred_plan P r
  let readout := atStage (Fin.last r) (fun z : HistoryBasis E B r => some z) none
  refine ⟨StageBasis E B r, inferInstance, Q, readout, fun i event => ?_⟩
  rw [hQ, pack_stage_event]
  unfold historyProbability
  simp only [eventProbability]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro b _
  change (if ∃ z : HistoryBasis E B r,
    atStage (Fin.last r) some none ⟨Fin.last r, (h, b)⟩ = some z ∧ event z.1 z.2 then
    ‖P.amplitude i r h b‖ ^ 2 else 0) = _
  simp [at_stage_selected]

/-- The delayed process is also a coherent bit-query plan with the same
widths on the active rounds, preserving the probability of either output bit. -/
theorem defer_measurements_bit_plan (P : InstrumentPhasePlan E B a width) (r : Nat) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ Q : Plan (Fin (a + 2)) D (stoppedWidth width r),
        (∃ gates : Nat → (EuclideanSpace ℂ D →ₗᵢ[ℂ] EuclideanSpace ℂ D),
          ∀ t x, gates t x = Q.post t x) ∧
        ∀ (i : Fin (a + 1)) (c : Bool),
          eventProbability (fun d => Q.output d = c) (Q.state r (thresholdAnswer i)) =
            P.historyProbability r i (fun h b => P.output r h b = c) := by
  obtain ⟨Q, hQ⟩ := deferred_plan P r
  let out := atStage (Fin.last r) (fun z : HistoryBasis E B r => P.output r z.1 z.2) false
  obtain ⟨D, finite, R, hg, hR⟩ := phase_plan_to_bit_plan Q r out
  refine ⟨D, finite, R, hg, fun i c => ?_⟩
  rw [hR, hQ, pack_stage_event]
  unfold historyProbability
  simp only [eventProbability]
  rw [Fintype.sum_prod_type]
  simp [out, at_stage_selected, historyVector]

end InstrumentPhasePlan

end NPOracle.QuantumQuery
