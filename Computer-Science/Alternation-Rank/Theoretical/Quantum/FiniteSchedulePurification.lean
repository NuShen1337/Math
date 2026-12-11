import Theoretical.Quantum.OrderedBitGramSDP

open scoped BigOperators

namespace NPOracle.QuantumQuery

open OrderedAdversary OrderedGramSDP

variable {Ω : Type} {B : Ω → Type}

private def branchState (ω : Ω) (x : EuclideanSpace ℂ (Σ ω, B ω)) : EuclideanSpace ℂ (B ω) :=
  WithLp.toLp 2 fun b => x ⟨ω, b⟩

private def jointState (x : (ω : Ω) → EuclideanSpace ℂ (B ω)) : EuclideanSpace ℂ (Σ ω, B ω) :=
  WithLp.toLp 2 fun b => x b.1 b.2

private theorem joint_state_norm_sq [Fintype Ω] [∀ ω, Fintype (B ω)]
    (x : (ω : Ω) → EuclideanSpace ℂ (B ω)) :
    ‖jointState x‖ ^ 2 = ∑ ω, ‖x ω‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_sigma' (fun ω (b : B ω) => ‖x ω b‖ ^ 2)

private def jointGate [Fintype Ω] [∀ ω, Fintype (B ω)]
    (U : (ω : Ω) → EuclideanSpace ℂ (B ω) →ₗᵢ[ℂ] EuclideanSpace ℂ (B ω)) :
    EuclideanSpace ℂ (Σ ω, B ω) →ₗᵢ[ℂ] EuclideanSpace ℂ (Σ ω, B ω) where
  toLinearMap :=
    { toFun := fun x => jointState fun ω => U ω (branchState ω x)
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ⟨ω, b⟩
        change U ω (branchState ω x + branchState ω y) b =
          U ω (branchState ω x) b + U ω (branchState ω y) b
        simp
      map_smul' := by
        intro c x
        apply PiLp.ext
        rintro ⟨ω, b⟩
        change U ω (c • branchState ω x) b = c * U ω (branchState ω x) b
        simp }
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖jointState fun ω => U ω (branchState ω x)‖ ^ 2 = ‖x‖ ^ 2
    rw [joint_state_norm_sq]
    simp only [LinearIsometry.norm_map]
    exact (joint_state_norm_sq (fun ω => branchState ω x)).symm

private noncomputable def weightedState (weight : Ω → ℝ) (x : (ω : Ω) → EuclideanSpace ℂ (B ω)) :
    EuclideanSpace ℂ (Σ ω, B ω) :=
  jointState fun ω => (Real.sqrt (weight ω) : ℂ) • x ω

private theorem weighted_state_unit [Fintype Ω] [∀ ω, Fintype (B ω)]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hmass : ∑ ω, weight ω = 1)
    (x : (ω : Ω) → EuclideanSpace ℂ (B ω)) (hunit : ∀ ω, ‖x ω‖ = 1) :
    ‖weightedState weight x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  unfold weightedState
  rw [joint_state_norm_sq]
  simpa [hunit, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt, hw] using hmass

private theorem weighted_state_probability [Fintype Ω] [∀ ω, Fintype (B ω)]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (x : (ω : Ω) → EuclideanSpace ℂ (B ω)) (event : (Σ ω, B ω) → Prop) :
    eventProbability event (weightedState weight x) =
      ∑ ω, weight ω * eventProbability (fun b => event ⟨ω, b⟩) (x ω) := by
  classical
  unfold eventProbability
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : event ⟨ω, b⟩
  · simp only [hb, ite_true]
    change ‖(Real.sqrt (weight ω) : ℂ) * x ω b‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw ω)]
  · simp [hb]

/-- Orthogonal branch labels purify a finite probabilistic mixture. Branches
that have stopped use the empty phase word and the identity gate, so one may
pad all branches to a dominating fixed schedule while preserving every score. -/
theorem purify_finite_phase_schedules [Fintype Ω] [∀ ω, Fintype (B ω)]
    {a R : Nat} {width : Nat → Nat} (r : Ω → Nat) (w : Ω → Nat → Nat)
    (hrounds : ∀ ω, r ω ≤ R) (hwidth : ∀ ω t, t < r ω → w ω t ≤ width t)
    (P : (ω : Ω) → PhasePlan (B ω) a (w ω))
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hmass : ∑ ω, weight ω = 1) :
    ∃ Q : PhasePlan (Σ ω, B ω) a width, ∀ i (E : (Σ ω, B ω) → Prop),
      eventProbability E (Q.state R i) =
        ∑ ω, weight ω * eventProbability (fun b => E ⟨ω, b⟩) ((P ω).state (r ω) i) := by
  let cuts (t : Nat) (b : Σ ω, B ω) :=
    if t < r b.1 then (P b.1).cuts t b.2 else []
  let gate (t : Nat) (ω : Ω) := if t < r ω then (P ω).post t else LinearIsometry.id
  let Q : PhasePlan (Σ ω, B ω) a width :=
    { initial := weightedState weight (fun ω => (P ω).initial)
      unit_initial := weighted_state_unit weight hw hmass _ (fun ω => (P ω).unit_initial)
      cuts := cuts
      bounded := fun t b => by
        by_cases hb : t < r b.1
        · simpa only [cuts, ite_eq_left hb] using ((P b.1).bounded t b.2).trans (hwidth b.1 t hb)
        · simp [cuts, hb]
      post := fun t => jointGate (gate t) }
  have hstate (i : Fin (a + 1)) (t : Nat) :
      Q.state t i = weightedState weight (fun ω => (P ω).state (min t (r ω)) i) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change jointGate (gate t) (phaseState (fun b => batchPhaseWord (cuts t b) i)
        (Q.state t i)) = _
      rw [ih]
      apply PiLp.ext
      rintro ⟨ω, b⟩
      have phaseScale :
          branchState ω (phaseState (fun b => batchPhaseWord (cuts t b) i)
            (weightedState weight (fun u => (P u).state (min t (r u)) i))) =
          (Real.sqrt (weight ω) : ℂ) • phaseState
            (fun b => batchPhaseWord (cuts t ⟨ω, b⟩) i) ((P ω).state (min t (r ω)) i) := by
        apply PiLp.ext
        intro c
        cases hbit : batchPhaseWord (cuts t ⟨ω, c⟩) i <;>
          simp [phaseState, hbit, branchState, weightedState, jointState]
      change gate t ω (branchState ω (phaseState (fun b => batchPhaseWord (cuts t b) i)
        (weightedState weight (fun u => (P u).state (min t (r u)) i)))) b =
        ((Real.sqrt (weight ω) : ℂ) • (P ω).state (min (t + 1) (r ω)) i) b
      rw [phaseScale, map_smul]
      by_cases ht : t < r ω
      · simp only [gate, cuts, ite_eq_left ht, min_eq_left ht.le, min_eq_left (Nat.succ_le_of_lt ht)]
        rfl
      · simp only [gate, cuts, ite_eq_right ht, min_eq_right (Nat.le_of_not_gt ht),
          min_eq_right ((Nat.le_of_not_gt ht).trans (Nat.le_succ t)), LinearIsometry.id_apply]
        rfl
  refine ⟨Q, fun i E => ?_⟩
  rw [hstate, weighted_state_probability weight hw]
  simp only [min_eq_right (hrounds _)]

/-- Finite mixtures of complex-linear bit-query plans admit a single
bit-query circuit with the dominating schedule and the same output distribution. -/
theorem purify_finite_bit_schedules [Fintype Ω] [∀ ω, Fintype (B ω)]
    {a R : Nat} {width : Nat → Nat} (r : Ω → Nat) (w : Ω → Nat → Nat)
    (hrounds : ∀ ω, r ω ≤ R) (hwidth : ∀ ω t, t < r ω → w ω t ≤ width t)
    (P : (ω : Ω) → Plan (Fin (a + 2)) (B ω) (w ω))
    (gates : (ω : Ω) → Nat → (EuclideanSpace ℂ (B ω) →ₗᵢ[ℂ] EuclideanSpace ℂ (B ω)))
    (hgates : ∀ ω t, t < r ω → ∀ x, gates ω t x = (P ω).post t x)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hmass : ∑ ω, weight ω = 1) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ Q : Plan (Fin (a + 2)) D (stoppedWidth width R),
        (∃ post : Nat → (EuclideanSpace ℂ D →ₗᵢ[ℂ] EuclideanSpace ℂ D),
          ∀ t x, post t x = Q.post t x) ∧
        ∀ (i : Fin (a + 1)) (c : Bool),
          eventProbability (fun d => Q.output d = c) (Q.state R (thresholdAnswer i)) =
            ∑ ω, weight ω *
              eventProbability (fun b => (P ω).output b = c) ((P ω).state (r ω) (thresholdAnswer i)) := by
  classical
  choose phase hphase using fun ω => ordered_bit_plan_phase_form (P ω) (r ω) (gates ω) (hgates ω)
  obtain ⟨Qphase, hQ⟩ := purify_finite_phase_schedules r w hrounds hwidth phase weight hw hmass
  let out (b : Σ ω, B ω) := (P b.1).output b.2
  obtain ⟨D, finite, Q, hg, hp⟩ := phase_plan_to_bit_plan Qphase R out
  refine ⟨D, finite, Q, hg, fun i c => ?_⟩
  rw [hp i c, hQ i (fun b => out b = c)]
  exact Finset.sum_congr rfl fun ω _ => by rw [hphase ω i]

/-- If each active branch uses at most the path budget in any single batch,
padding every batch to the path budget realizes the mixture's guarantee. -/
theorem linear_bit_achieves_of_finite_schedule_mixture [Fintype Ω] [∀ ω, Fintype (B ω)]
    {a R budget : Nat} {p : ℝ} (r : Ω → Nat) (w : Ω → Nat → Nat)
    (hrounds : ∀ ω, r ω ≤ R) (hbudget : ∀ ω, (∑ t : Fin (r ω), w ω t.val) ≤ budget)
    (P : (ω : Ω) → Plan (Fin (a + 2)) (B ω) (w ω))
    (gates : (ω : Ω) → Nat → (EuclideanSpace ℂ (B ω) →ₗᵢ[ℂ] EuclideanSpace ℂ (B ω)))
    (hgates : ∀ ω t, t < r ω → ∀ x, gates ω t x = (P ω).post t x)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hmass : ∑ ω, weight ω = 1)
    (hs : ∀ i : Fin (a + 1), p ≤ ∑ ω, weight ω *
      eventProbability (fun b => (P ω).output b = parityLabel i) ((P ω).state (r ω) (thresholdAnswer i))) :
    LinearBitAchieves a (fun _ => budget) R p := by
  have hwidth (ω : Ω) (t : Nat) (ht : t < r ω) : w ω t ≤ budget :=
    (Finset.single_le_sum (f := fun j : Fin (r ω) => w ω j.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨t, ht⟩)).trans (hbudget ω)
  obtain ⟨D, finite, Q, ⟨post, hpost⟩, hQ⟩ :=
    purify_finite_bit_schedules r w hrounds hwidth P gates hgates weight hw hmass
  exact ⟨D, finite, Q, ⟨post, fun t _ x => hpost t x⟩, fun i => (hQ i (parityLabel i)).symm ▸ hs i⟩

end NPOracle.QuantumQuery
