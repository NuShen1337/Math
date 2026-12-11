import Theoretical.Quantum.GramRealization
import Theoretical.Quantum.OrderedGramSDPModel
import Theoretical.Quantum.OrderedPhase

open scoped BigOperators ComplexOrder

namespace NPOracle.OrderedGramSDP

open OrderedAdversary PhaseGram

variable {a r : Nat} {width : Nat → Nat} {p : ℝ}

theorem twist_gram_eq_conj {a : Nat} (word : Fin (a + 1) → Bool) (M : RankMatrix a) :
    twistGram word M =
      Matrix.diagonal (fun i => if word i then (-1 : ℂ) else 1) * M *
        Matrix.diagonal (fun i => if word i then (-1 : ℂ) else 1) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases hi : word i <;> cases hj : word j <;> simp [twistGram, hi, hj]

section Sectors

variable {B S : Type} [Fintype B] [Fintype S]

private noncomputable def sectorGram (label : B → S) (v : Fin (a + 1) → EuclideanSpace ℂ B) (s : S) : RankMatrix a :=
  Matrix.gram ℂ fun i => basisMask (fun b => label b = s) (v i)

private theorem sector_sum (label : B → S) (v : Fin (a + 1) → EuclideanSpace ℂ B) :
    ∑ s, sectorGram label v s = Matrix.gram ℂ v := by
  classical
  ext i j
  have he (b : B) (s : S) :
      inner ℂ (basisMask (fun b => label b = s) (v i) b)
        (basisMask (fun b => label b = s) (v j) b) =
      if label b = s then inner ℂ (v i b) (v j b) else 0 := by
    by_cases h : label b = s <;> simp [basisMask_apply, h]
  simp only [Matrix.sum_apply, sectorGram, Matrix.gram_apply, PiLp.inner_apply, he]
  rw [Finset.sum_comm]
  simp

omit [Fintype S] in
private theorem sector_phase (label : B → S) (word : S → Fin (a + 1) → Bool)
    (v : Fin (a + 1) → EuclideanSpace ℂ B) (s : S) :
    sectorGram label (fun i => phaseState (fun b => word (label b) i) (v i)) s =
      twistGram (word s) (sectorGram label v s) := by
  classical
  have he (i : Fin (a + 1)) :
      basisMask (fun b => label b = s) (phaseState (fun b => word (label b) i) (v i)) =
        if word s i then -(basisMask (fun b => label b = s) (v i)) else basisMask (fun b => label b = s) (v i) := by
    apply PiLp.ext
    intro b
    by_cases h : label b = s <;> cases hsign : word s i <;> simp [basisMask_apply, phaseState, h, hsign]
  ext i j
  simp only [sectorGram, Matrix.gram_apply, twistGram, Matrix.of_apply, he]
  cases word s i <;> cases word s j <;> simp

private theorem phase_sector_sum (label : B → S) (word : S → Fin (a + 1) → Bool)
    (v : Fin (a + 1) → EuclideanSpace ℂ B) :
    ∑ s, twistGram (word s) (sectorGram label v s) =
      Matrix.gram ℂ (fun i => phaseState (fun b => word (label b) i) (v i)) := by
  simp_rw [← sector_phase]
  exact sector_sum _ _

end Sectors

private theorem sector_diagonal {B : Type} [Fintype B] (out : B → Bool)
    (v : Fin (a + 1) → EuclideanSpace ℂ B) (c : Bool) (i : Fin (a + 1)) :
    (sectorGram out v c i i).re = eventProbability (fun b => out b = c) (v i) := by
  classical
  change RCLike.re (inner ℂ (basisMask (fun b => out b = c) (v i)) (basisMask (fun b => out b = c) (v i))) = _
  rw [inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  unfold eventProbability
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : out b = c <;> simp [basisMask_apply, hb]

/-- The orthogonal sectors of any fixed-schedule phase plan give a feasible
point of the Gram program. The same diagonal entries give its success rates. -/
theorem feasible_of_phase_achieves (h : PhaseAchieves a width r p) : Nonempty (FeasiblePoint a width r p) := by
  obtain ⟨B, finite, P, out, hp⟩ := h
  let _ : Fintype B := finite
  let label (t : Fin r) (b : B) : LegalWord a (width t.val) :=
    ⟨batchPhaseWord (P.cuts t b), P.cuts t b, P.bounded t b, rfl⟩
  let G (t : Fin (r + 1)) := Matrix.gram ℂ (P.state t)
  let M (t : Fin r) := sectorGram (label t) (P.state t)
  let Z := sectorGram out (P.state r)
  refine ⟨{
    gram := G
    sector := M
    measurement := Z
    start := ?_
    sector_psd := ?_
    split := ?_
    queried := ?_
    measurement_psd := ?_
    measurement_sum := ?_
    success := ?_ }⟩
  · intro i j
    change inner ℂ P.initial P.initial = 1
    simp [inner_self_eq_norm_sq_to_K, P.unit_initial]
  · exact fun t w => Matrix.posSemidef_gram ℂ _
  · exact fun t => sector_sum _ _
  · intro t
    rw [phase_sector_sum (label t) Subtype.val (P.state t)]
    ext i j
    let run (k : Fin (a + 1)) :=
      phaseState (fun b => batchPhaseWord (P.cuts t b) k) (P.state t k)
    change inner ℂ (run i) (run j) = inner ℂ (P.post t (run i)) (P.post t (run j))
    exact ((P.post t).inner_map_map _ _).symm
  · exact fun b => Matrix.posSemidef_gram ℂ _
  · exact sector_sum _ _
  · intro i
    rw [show (Z (parityLabel i) i i).re = _ from sector_diagonal out (P.state r) (parityLabel i) i]
    exact hp i

/-- A single batch supplies a phase-word Gram and its positive readout decomposition. -/
theorem single_batch_readout_of_phase_achieves {m : Nat}
    (h : PhaseAchieves a (fun _ => m) 1 p) :
    ∃ G : RankMatrix a, PureBatchGram m G ∧ ∃ P : Bool → RankMatrix a,
      (∀ c, (P c).PosSemidef) ∧ P false + P true = G ∧
      ∀ i, p ≤ (P (parityLabel i) i i).re := by
  obtain ⟨B, finite, plan, out, hp⟩ := h
  let _ : Fintype B := finite
  let G := Matrix.gram ℂ (plan.state 1)
  let P := sectorGram out (plan.state 1)
  refine ⟨G, ?_, P, fun c => Matrix.posSemidef_gram ℂ _, ?_, ?_⟩
  · refine ⟨B, finite, plan.cuts 0, plan.initial, plan.bounded 0, plan.unit_initial, ?_⟩
    intro i j
    let query (k : Fin (a + 1)) :=
      phaseState (fun b => batchPhaseWord (plan.cuts 0 b) k) plan.initial
    change inner ℂ (query i) (query j) = inner ℂ (plan.post 0 (query i)) (plan.post 0 (query j))
    exact ((plan.post 0).inner_map_map _ _).symm
  · simpa only [Fintype.sum_bool, add_comm] using sector_sum out (plan.state 1)
  · intro i
    rw [show (P (parityLabel i) i i).re = _ from sector_diagonal out (plan.state 1) (parityLabel i) i]
    exact hp i

section FiniteWorkspace

variable {C D : Type}

private noncomputable def extendBasis (e : C ↪ D) (x : EuclideanSpace ℂ C) : EuclideanSpace ℂ D := by
  classical
  exact WithLp.toLp 2 fun d => if h : ∃ c, e c = d then x (Classical.choose h) else 0

private theorem extend_basis_apply (e : C ↪ D) (x : EuclideanSpace ℂ C) (c : C) :
    extendBasis e x (e c) = x c := by
  classical
  let h : ∃ u, e u = e c := ⟨c, rfl⟩
  change (if g : ∃ u, e u = e c then x (Classical.choose g) else 0) = x c
  rw [dite_eq_left h, e.injective (Classical.choose_spec h)]

private theorem extend_basis_zero (e : C ↪ D) (x : EuclideanSpace ℂ C) (d : D)
    (h : ¬ ∃ c, e c = d) : extendBasis e x d = 0 := by
  simp [extendBasis, h]

private theorem sum_over_embedding {R : Type} [AddCommMonoid R] [Fintype C] [Fintype D]
    (e : C ↪ D) (f : D → R) (h : ∀ d, (¬ ∃ c, e c = d) → f d = 0) :
    ∑ d, f d = ∑ c, f (e c) := by
  classical
  rw [← Finset.sum_map (f := f) (s := Finset.univ) (e := e)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro d _ hd
  exact h d fun ⟨c, hc⟩ => hd (Finset.mem_map.mpr ⟨c, Finset.mem_univ _, hc⟩)

private theorem gram_extend_basis [Fintype C] [Fintype D] (e : C ↪ D)
    (v : Fin (a + 1) → EuclideanSpace ℂ C) :
    Matrix.gram ℂ (fun i => extendBasis e (v i)) = Matrix.gram ℂ v := by
  ext i j
  simp only [Matrix.gram_apply, PiLp.inner_apply]
  rw [sum_over_embedding e _ (fun d h => by simp [extend_basis_zero _ _ _ h])]
  simp only [extend_basis_apply]

private theorem phase_extend_basis (e : C ↪ D) (x : EuclideanSpace ℂ C) (f : D → Bool) (g : C → Bool)
    (h : ∀ c, f (e c) = g c) :
    phaseState f (extendBasis e x) = extendBasis e (phaseState g x) := by
  classical
  apply PiLp.ext
  intro d
  by_cases he : ∃ c, e c = d
  · obtain ⟨c, rfl⟩ := he
    change (if f (e c) then -(extendBasis e x (e c)) else extendBasis e x (e c)) = _
    rw [h, extend_basis_apply, extend_basis_apply]
    rfl
  · change (if f d then -(extendBasis e x d) else extendBasis e x d) = _
    simp [extend_basis_zero _ _ _ he]

private theorem event_extend_basis [Fintype C] [Fintype D] (e : C ↪ D) (x : EuclideanSpace ℂ C)
    (event : D → Prop) : eventProbability event (extendBasis e x) = eventProbability (fun c => event (e c)) x := by
  classical
  unfold eventProbability
  rw [sum_over_embedding e _ (fun d h => by simp [extend_basis_zero _ _ _ h])]
  simp only [extend_basis_apply]

private def joinStates (v : C → EuclideanSpace ℂ D) : EuclideanSpace ℂ (C × D) :=
  WithLp.toLp 2 fun cd => v cd.1 cd.2

private theorem gram_join_states [Fintype C] [Fintype D] (v : Fin (a + 1) → C → EuclideanSpace ℂ D) :
    Matrix.gram ℂ (fun i => joinStates (v i)) = ∑ c, Matrix.gram ℂ (fun i => v i c) := by
  ext i j
  simp only [Matrix.gram_apply, Matrix.sum_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  rfl

private theorem twist_gram_vector [Fintype D] (s : Fin (a + 1) → Bool) (v : Fin (a + 1) → EuclideanSpace ℂ D) :
    Matrix.gram ℂ (fun i => if s i then -(v i) else v i) = twistGram s (Matrix.gram ℂ v) := by
  ext i j
  cases hi : s i <;> cases hj : s j <;> simp [twistGram, hi, hj]

end FiniteWorkspace

abbrev Workspace (a r : Nat) (width : Nat → Nat) :=
  ((Σ t : Fin r, LegalWord a (width t.val)) ⊕ Bool) × Fin (a + 1)

private def stageEmbedding (t : Fin r) :
    (LegalWord a (width t.val) × Fin (a + 1)) ↪ Workspace a r width where
  toFun z := (Sum.inl ⟨t, z.1⟩, z.2)
  inj' := by
    rintro ⟨w, i⟩ ⟨w', j⟩ h
    simp only [Prod.mk.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h ⊢
    exact h

private def outcomeEmbedding : (Bool × Fin (a + 1)) ↪ Workspace a r width where
  toFun z := (Sum.inr z.1, z.2)
  inj' := by
    rintro ⟨b, i⟩ ⟨b', j⟩ h
    simpa only [Prod.mk.injEq, Sum.inr.injEq] using h

private noncomputable def sectorCuts (t : Nat) (b : Workspace a r width) : List (ThresholdPhase a) :=
  match b.1 with
  | Sum.inl ⟨s, w⟩ => if s.val = t then Classical.choose w.property else []
  | Sum.inr _ => []

private theorem sector_cuts_bound (t : Nat) (b : Workspace a r width) : (sectorCuts t b).length ≤ width t := by
  rcases b with ⟨⟨s, w⟩ | c, i⟩
  · by_cases h : s.val = t
    · simpa [sectorCuts, h] using (Classical.choose_spec w.property).1
    · simp [sectorCuts, h]
  · simp [sectorCuts]

private theorem sector_cuts_word (t : Fin r) (w : LegalWord a (width t.val)) (i j : Fin (a + 1)) :
    batchPhaseWord (sectorCuts t (stageEmbedding (width := width) t (w, j))) i = w.val i := by
  change batchPhaseWord (if t.val = t.val then Classical.choose w.property else []) i = _
  rw [ite_eq_left rfl]
  exact congrFun (Classical.choose_spec w.property).2 i

private noncomputable def stageVectors (F : FeasiblePoint a width r p) (t : Fin r) (i : Fin (a + 1)) :
    EuclideanSpace ℂ (Workspace a r width) :=
  extendBasis (stageEmbedding t) (joinStates fun w => gramColumns (F.sector t w) i)

private noncomputable def outcomeVectors (F : FeasiblePoint a width r p) (i : Fin (a + 1)) :
    EuclideanSpace ℂ (Workspace a r width) :=
  extendBasis outcomeEmbedding (joinStates fun c => gramColumns (F.measurement c) i)

private theorem stage_vectors_gram (F : FeasiblePoint a width r p) (t : Fin r) :
    Matrix.gram ℂ (stageVectors F t) = F.gram t.castSucc := by
  unfold stageVectors
  rw [gram_extend_basis, gram_join_states]
  simp_rw [gram_columns _ (F.sector_psd t _)]
  exact F.split t

private theorem outcome_vectors_gram (F : FeasiblePoint a width r p) :
    Matrix.gram ℂ (outcomeVectors F) = F.gram (Fin.last r) := by
  unfold outcomeVectors
  rw [gram_extend_basis, gram_join_states]
  simp_rw [gram_columns _ (F.measurement_psd _)]
  exact F.measurement_sum

private theorem stage_after_gram (F : FeasiblePoint a width r p) (t : Fin r) :
    Matrix.gram ℂ (fun i => phaseState (fun b => batchPhaseWord (sectorCuts t b) i) (stageVectors F t i)) =
      F.gram t.succ := by
  have hblock (i : Fin (a + 1)) :
      phaseState (fun b => batchPhaseWord (sectorCuts t b) i) (stageVectors F t i) =
        extendBasis (stageEmbedding t) (joinStates fun w =>
          if w.val i then -(gramColumns (F.sector t w) i) else gramColumns (F.sector t w) i) := by
    rw [stageVectors, phase_extend_basis _ _ _ (fun z => z.1.val i) (fun ⟨w, j⟩ => sector_cuts_word t w i j)]
    apply congrArg (extendBasis (stageEmbedding t))
    apply PiLp.ext
    rintro ⟨w, j⟩
    cases h : w.val i <;> simp [phaseState, joinStates, h]
  simp_rw [hblock]
  rw [gram_extend_basis, gram_join_states]
  simp_rw [twist_gram_vector, gram_columns _ (F.sector_psd t _)]
  exact F.queried t

private def workspaceOutput (b : Workspace a r width) : Bool :=
  match b.1 with
  | Sum.inl _ => false
  | Sum.inr c => c

private theorem outcome_vectors_event (F : FeasiblePoint a width r p) (i : Fin (a + 1)) (c : Bool) :
    eventProbability (fun b => workspaceOutput b = c) (outcomeVectors F i) = (F.measurement c i i).re := by
  classical
  rw [outcomeVectors, event_extend_basis]
  have hdiag := congrArg Complex.re (congrFun (congrFun (gram_columns _ (F.measurement_psd c)) i) i)
  change RCLike.re (inner ℂ (gramColumns (F.measurement c) i) (gramColumns (F.measurement c) i)) = _ at hdiag
  rw [inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq] at hdiag
  unfold eventProbability
  rw [Fintype.sum_prod_type]
  change (∑ b : Bool, ∑ j, @ite ℝ (b = c) (Classical.propDecidable _)
    (‖gramColumns (F.measurement b) i j‖ ^ 2) 0) = _
  cases c <;> simpa [Fintype.sum_bool] using hdiag

private theorem start_vector {B : Type} [Fintype B] (v : Fin (a + 1) → EuclideanSpace ℂ B)
    (h : ∀ i j, Matrix.gram ℂ v i j = 1) : ‖v 0‖ = 1 ∧ ∀ i, v i = v 0 := by
  have hn (i : Fin (a + 1)) : ‖v i‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (Matrix.gram ℂ v i i).re = 1
    rw [h]
    rfl
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    simpa using hn 0
  · intro i
    have hd : ‖v i - v 0‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hn, hn]
      change 1 - 2 * (Matrix.gram ℂ v i 0).re + 1 = 0
      rw [h]
      norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hd))

/-- A feasible point can be realized in one finite workspace. Each stage uses
one orthogonal sector per legal word, and the output sectors realize the
two measurement matrices. -/
theorem phase_achieves_of_feasible (F : FeasiblePoint a width r p) : PhaseAchieves a width r p := by
  classical
  let B := Workspace a r width
  let v (t : Fin (r + 1)) : Fin (a + 1) → EuclideanSpace ℂ B :=
    Fin.lastCases (outcomeVectors F) (stageVectors F) t
  have hv (t : Fin (r + 1)) : Matrix.gram ℂ (v t) = F.gram t := by
    refine Fin.lastCases ?_ (fun s => ?_) t
    · simpa only [v, Fin.lastCases_last] using outcome_vectors_gram F
    · simpa only [v, Fin.lastCases_castSucc] using stage_vectors_gram F s
  have hstart : ‖v 0 0‖ = 1 ∧ ∀ i, v 0 i = v 0 0 := by
    apply start_vector
    rw [hv]
    exact F.start
  have gates (t : Fin r) : ∃ U : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B, ∀ i,
      U (phaseState (fun b => batchPhaseWord (sectorCuts t b) i) (v t.castSucc i)) = v t.succ i := by
    apply exists_isometry_of_equal_gram
    rw [hv]
    simpa only [v, Fin.lastCases_castSucc] using stage_after_gram F t
  let P : PhasePlan B a width :=
    { initial := v 0 0
      unit_initial := hstart.1
      cuts := sectorCuts
      bounded := sector_cuts_bound
      post t := if h : t < r then Classical.choose (gates ⟨t, h⟩) else LinearIsometry.id }
  have hP (t : Nat) (ht : t ≤ r) (i : Fin (a + 1)) :
      P.state t i = v ⟨t, Nat.lt_succ_of_le ht⟩ i := by
    induction t with
    | zero => exact (hstart.2 i).symm
    | succ t ih =>
      have h : t < r := ht
      let s : Fin r := ⟨t, h⟩
      have hs : P.state t i = v s.castSucc i := ih h.le
      change P.post t (phaseState (fun b => batchPhaseWord (sectorCuts t b) i) (P.state t i)) = v s.succ i
      rw [hs]
      change (if ht : t < r then Classical.choose (gates ⟨t, ht⟩) else LinearIsometry.id)
        (phaseState (fun b => batchPhaseWord (sectorCuts t b) i) (v s.castSucc i)) = _
      rw [dite_eq_left h]
      exact Classical.choose_spec (gates s) i
  refine ⟨B, inferInstance, P, workspaceOutput, ?_⟩
  intro i
  have hf : P.state r i = outcomeVectors F i := by
    rw [hP r le_rfl i]
    change Fin.lastCases (motive := fun _ => Fin (a + 1) → EuclideanSpace ℂ B)
      (outcomeVectors F) (stageVectors F) (Fin.last r) i = _
    rw [Fin.lastCases_last]
  rw [hf, outcome_vectors_event]
  exact F.success i

/-- The attainable worst-case success thresholds of the fixed phase schedule
are exactly the feasible objective thresholds of the Gram SDP. -/
theorem gram_sdp_iff_phase_achieves :
    Nonempty (FeasiblePoint a width r p) ↔ PhaseAchieves a width r p :=
  ⟨fun ⟨F⟩ => phase_achieves_of_feasible F, feasible_of_phase_achieves⟩

end NPOracle.OrderedGramSDP
