import Theoretical.Witness.ConditionalWitnessModel
import Theoretical.Witness.WitnessSchedule

open scoped BigOperators

namespace NPOracle

private theorem weighted_event_mono {Ω : Type} [Fintype Ω] (prior : Ω → ℝ)
    (hp : ∀ z, 0 ≤ prior z) {P Q : Ω → Prop} (h : ∀ z, P z → Q z) :
    weightedEventMass prior P ≤ weightedEventMass prior Q := by
  classical
  unfold weightedEventMass
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (hp z)
  by_cases hz : P z
  · simp [hz, h z hz]
  · rw [ite_eq_right hz]
    split <;> positivity

private theorem weighted_event_or {Ω : Type} [Fintype Ω] (prior : Ω → ℝ)
    (hp : ∀ z, 0 ≤ prior z) (P Q : Ω → Prop) :
    weightedEventMass prior (fun z => P z ∨ Q z) ≤
      weightedEventMass prior P + weightedEventMass prior Q := by
  classical
  unfold weightedEventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases hP : P z <;> by_cases hQ : Q z <;> simp [hP, hQ, hp z]

private theorem weighted_event_list_union {Ω C : Type} [Fintype Ω] (prior : Ω → ℝ)
    (hp : ∀ z, 0 ≤ prior z) (xs : List C) (hit : Ω → C → Prop) (loss : ℝ)
    (hc : ∀ c ∈ xs, weightedEventMass prior (fun z => hit z c) ≤ loss) :
    weightedEventMass prior (fun z => ∃ c ∈ xs, hit z c) ≤ (xs.length : ℝ) * loss := by
  induction xs with
  | nil => simp [weightedEventMass]
  | cons c xs ih =>
    have hsplit : (fun z => ∃ a ∈ c :: xs, hit z a) =
        fun z => hit z c ∨ ∃ a ∈ xs, hit z a := by
      funext z
      apply propext
      simp [List.mem_cons]
    rw [hsplit]
    have hhead := hc c List.mem_cons_self
    have htail := ih fun a ha => hc a (List.mem_cons_of_mem _ ha)
    exact (weighted_event_or prior hp _ _).trans (by simp only [List.length_cons, Nat.cast_succ]; linarith)

private theorem mismatch_direction {P Q : Prop} (h : Q → P)
    (hne : @decide P (Classical.propDecidable _) ≠ @decide Q (Classical.propDecidable _)) :
    P ∧ ¬ Q := by
  classical
  constructor
  · by_contra hn
    exact hne (by simp only [decide_eq_false hn, decide_eq_false (mt h hn)])
  · intro hQ
    exact hne (by simp only [decide_eq_true (h hQ), decide_eq_true hQ])

/-- M2 with arbitrary correlated marks and a conditional collision bound.
Only the one-address marginals of the observation fiber are used. -/
theorem witness_mismatch_weighted {labels marks : Nat} {S : Type}
    {le : S → S → Prop} (hrefl : ∀ F, le F F) {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i)
    (F : S) (z₀ : Witnesses labels marks)
    (prior : ObservedWitnesses (active F) z₀ → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (collision : ℝ) (hn : 0 ≤ collision)
    (hcollision : ∀ a, weightedEventMass prior (fun z => NewlyMarked (active F) z.val a) ≤ collision)
    (q : WitnessQuestion labels marks) :
    weightedEventMass prior (fun z => q.answer (active F) z₀ ≠ q.monotoneAnswer le active F z.val) ≤
      (q.cost : ℝ) * collision := by
  classical
  let Ω := ObservedWitnesses (active F) z₀
  cases q with
  | member a =>
    have hsub (z : Ω) (h : (WitnessQuestion.member a).answer (active F) z₀ ≠
        (WitnessQuestion.member a).monotoneAnswer le active F z.val) : NewlyMarked (active F) z.val a := by
      have he := (observation_iff_active_agreement _ _ _).mpr z.property a
      have hdir (hz : Marked (active F) z₀ a) : z.val a.1 = a.2 := (he.mpr hz).2
      have hh := mismatch_direction hdir h.symm
      exact ⟨fun ha => hh.2 (he.mp ⟨ha, hh.1⟩), hh.1⟩
    simpa only [WitnessQuestion.cost, Nat.cast_one, one_mul] using
      (weighted_event_mono prior hp hsub).trans (hcollision a)
  | nondet branches maxTests bounded =>
    let original := BranchQuery branches (Marked (active F) z₀)
    let sim (z : Ω) := SuccessorEnvelope le (fun H => BranchQuery branches (Marked (active H) z.val)) F
    have hdir (z : Ω) (h : sim z) : original := by
      obtain ⟨br, hbr, ha⟩ := envelope_minorant hrefl h
      exact ⟨br, hbr, fun a ha' =>
        ((observation_iff_active_agreement _ _ _).mpr z.property a.1).symm.trans (ha a ha')⟩
    by_cases horig : original
    · obtain ⟨br, hbr, ha⟩ := horig
      let hit (z : Ω) (a : Address labels marks × Bool) := NewlyMarked (active F) z.val a.1
      have hcover (z : Ω) (hneq : (WitnessQuestion.nondet branches maxTests bounded).answer
          (active F) z₀ ≠ (WitnessQuestion.nondet branches maxTests bounded).monotoneAnswer le active F z.val) :
          ∃ a ∈ br, hit z a := by
        have hsim : ¬ sim z := (mismatch_direction (hdir z) hneq).2
        have haccept : AcceptsBranch (Marked (active F) z.val) br := fun a hmem =>
          ((observation_iff_active_agreement _ _ _).mpr z.property a.1).trans (ha a hmem)
        exact mismatch_hits_accepting_branch (le := le) (active := active) hm hbr haccept hsim
      apply (weighted_event_mono prior hp hcover).trans
      apply (weighted_event_list_union prior hp br hit collision (fun a _ => hcollision a.1)).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bounded br hbr) hn
    · have hno (z : Ω) (hneq : (WitnessQuestion.nondet branches maxTests bounded).answer
          (active F) z₀ ≠ (WitnessQuestion.nondet branches maxTests bounded).monotoneAnswer le active F z.val) :
          False := horig (mismatch_direction (hdir z) hneq).1
      apply (weighted_event_mono prior hp hno).trans
      simp only [weightedEventMass, ite_false, mul_zero, Finset.sum_const_zero, WitnessQuestion.cost]
      positivity

private noncomputable def splitPrior {labels marks : Nat} (active : Fin labels → Prop) :
    Witnesses labels marks ≃ (({i : Fin labels // active i} → Fin marks) ×
      ({i : Fin labels // ¬ active i} → Fin marks)) := by
  classical
  refine
    { toFun := fun z => (fun i => z i.val, fun i => z i.val)
      invFun := fun p i => if hi : active i then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun z => funext fun i => by by_cases h : active i <;> simp [h]
      right_inv := fun p => ?_ }
  apply Prod.ext
  · funext i
    simp [i.property]
  · funext i
    simp [i.property]

private theorem lift_weighted_observations {labels marks : Nat} (active : Fin labels → Prop)
    (hmarks : 0 < marks) (prior : Witnesses labels marks → ℝ) (hprior : ∑ z, prior z = 1)
    (f : Witnesses labels marks → ℝ) (bound : ℝ)
    (hf : ∀ z₀, ∑ z : ObservedWitnesses active z₀, prior z.val * f z.val ≤
      (∑ z : ObservedWitnesses active z₀, prior z.val) * bound) :
    ∑ z, prior z * f z ≤ bound := by
  classical
  let A := {i : Fin labels // active i} → Fin marks
  let U := {i : Fin labels // ¬ active i} → Fin marks
  let e : Witnesses labels marks ≃ A × U := splitPrior active
  let z₀ (a : A) := e.symm (a, fun _ => ⟨0, hmarks⟩)
  let cond (a : A) := unseenWitnessProduct active (z₀ a)
  have hj (a : A) (u : U) : ((cond a).symm u).val = e.symm (a, u) := by
    funext i
    change (if hi : active i then z₀ a i else u ⟨i, hi⟩) =
      (if hi : active i then a ⟨i, hi⟩ else u ⟨i, hi⟩)
    by_cases h : active i <;> simp [h, z₀, e, splitPrior]
  have hf' (a : A) : (∑ u : U, prior (e.symm (a, u)) * f (e.symm (a, u))) ≤
      (∑ u : U, prior (e.symm (a, u))) * bound := by
    simpa only [← Equiv.sum_comp (cond a).symm, hj] using hf (z₀ a)
  calc
    _ = ∑ a : A, ∑ u : U, prior (e.symm (a, u)) * f (e.symm (a, u)) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    _ ≤ ∑ a : A, (∑ u : U, prior (e.symm (a, u))) * bound := Finset.sum_le_sum fun a _ => hf' a
    _ = _ := by
      have hsum : (∑ a : A, ∑ u : U, prior (e.symm (a, u))) = 1 :=
        (Fintype.sum_prod_type (fun p : A × U => prior (e.symm p))).symm.trans
          ((Equiv.sum_comp e.symm prior).trans hprior)
      rw [← Finset.sum_mul, hsum, one_mul]

/-- A conditional batch retains the square-root dependence on the
maximum point probability of an unseen mark. -/
theorem observed_witness_batch_dist_weighted {labels marks k : Nat} {S Addr Work : Type}
    [Fintype (BatchBasis Addr Work k)]
    {le : S → S → Prop} (hrefl : ∀ F, le F F) {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ j, active F j → active H j) (F : S)
    (z₀ : Witnesses labels marks)
    (prior : ObservedWitnesses (active F) z₀ → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (hmass : ∑ z, prior z = 1) (collision : ℝ) (hc : 0 ≤ collision)
    (hcollision : ∀ a, weightedEventMass prior (fun z => NewlyMarked (active F) z.val a) ≤ collision)
    (question : Addr → WitnessQuestion labels marks) (budget : Nat) (hbudget : ∀ a, (question a).cost ≤ budget)
    (x : EuclideanSpace ℂ (BatchBasis Addr Work k)) (hx : ‖x‖ = 1) :
    let original := fun a => (question a).answer (active F) z₀
    let simulate := fun (z : ObservedWitnesses (active F) z₀) a => (question a).monotoneAnswer le active F z.val
    ∑ z, prior z * dist (basisPermutation (batchPermutation original) x)
        (basisPermutation (batchPermutation (simulate z)) x) ≤ 2 * Real.sqrt (k * (budget : ℝ) * collision) := by
  classical
  let original := fun a => (question a).answer (active F) z₀
  let simulate := fun (z : ObservedWitnesses (active F) z₀) a => (question a).monotoneAnswer le active F z.val
  have haddr (a : Addr) :
      (∑ z, prior z * (if original a ≠ simulate z a then 1 else 0)) ≤ (budget : ℝ) * collision := by
    have he : (∑ z, prior z * (if original a ≠ simulate z a then 1 else 0)) =
        weightedEventMass prior (fun z => original a ≠ simulate z a) := by
      unfold weightedEventMass
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : original a = simulate z a <;> simp [hz]
    rw [he]
    exact (witness_mismatch_weighted hrefl hm F z₀ prior hp collision hc hcollision (question a)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hbudget a) hc)
  simpa only [mul_assoc] using coherent_batch_bound prior hp hmass original simulate x hx
    ((budget : ℝ) * collision) haddr

namespace WitnessSchedule

variable {B S : Type} [Fintype B] {labels marks : Nat}

private theorem weighted_stage_dist (schedule : WitnessSchedule B labels marks)
    {le : S → S → Prop} (hrefl : ∀ F, le F F) {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ j, active F j → active H j) (F : S) (hmarks : 0 < marks)
    (prior : Witnesses labels marks → ℝ) (hp : ∀ z, 0 ≤ prior z) (hmass : ∑ z, prior z = 1)
    (collision : ℝ) (hc : 0 ≤ collision) (hcollision : ObservationCollisionBound prior (active F) collision)
    (i : Nat) :
    let x z := runPrefix (schedule.original (active F)) (fun _ => schedule.initial) i z
    ∑ z, prior z * dist (schedule.original (active F) i z (x z)) (schedule.simulate le active F i z (x z))
      ≤ 2 * Real.sqrt ((schedule.batch i).width * ((schedule.batch i).budget : ℝ) * collision) := by
  classical
  dsimp only
  apply lift_weighted_observations (active F) hmarks prior hmass
  intro z₀
  let Ω := ObservedWitnesses (active F) z₀
  let mass := ∑ z : Ω, prior z.val
  have hmass₀ : 0 ≤ mass := Finset.sum_nonneg fun z _ => hp z.val
  by_cases hzero : mass = 0
  · have hz (z : Ω) : prior z.val = 0 := by
      have hh : prior z.val ≤ mass := Finset.single_le_sum (fun z _ => hp z.val) (Finset.mem_univ z)
      exact le_antisymm (by simpa [hzero] using hh) (hp z.val)
    simp only [hz, zero_mul, Finset.sum_const_zero, le_refl]
  let normalized (z : Ω) := prior z.val / mass
  have hpos : 0 < mass := lt_of_le_of_ne hmass₀ (Ne.symm hzero)
  have hnp (z : Ω) : 0 ≤ normalized z := div_nonneg (hp z.val) hmass₀
  have hnmass : ∑ z, normalized z = 1 := by
    unfold normalized
    rw [← Finset.sum_div, show (∑ z : Ω, prior z.val) = mass from rfl, div_self hzero]
  have hnc (a : Address labels marks) :
      weightedEventMass normalized (fun z => NewlyMarked (active F) z.val a) ≤ collision := by
    unfold weightedEventMass normalized
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    exact (div_le_iff₀ hpos).mpr (hcollision z₀ a)
  let batch := schedule.batch i
  let x := runPrefix (schedule.original (active F)) (fun _ => schedule.initial) i z₀
  have hx : ‖basisRelabel batch.layout x‖ = 1 := by
    rw [basisRelabel_norm]
    exact schedule.original_prestate_unit (active F) i z₀
  have hbatch := observed_witness_batch_dist_weighted (le := le) (active := active) hrefl hm F z₀
    normalized hnp hnmass collision hc hnc batch.question batch.budget batch.bounded
    (basisRelabel batch.layout x) hx
  dsimp only at hbatch
  simp_rw [normalized, div_mul_eq_mul_div, ← Finset.sum_div] at hbatch
  have hbatch' := (div_le_iff₀ hpos).mp hbatch
  rw [mul_comm _ mass] at hbatch'
  apply le_trans _ hbatch'
  apply Finset.sum_le_sum
  intro z _
  rw [schedule.original_prestate_eq (active F) i z₀ z]
  simp only [original, simulate, (schedule.post_isometry i).dist_eq, WitnessBatch.dist_applyAnswers,
    WitnessQuestion.answer_eq_of_observation z.property]
  exact le_rfl

/-- M3 under only a maximum conditional point probability for each unseen mark.
Mark coordinates may be correlated under the original probability distribution. -/
theorem event_error_of_collision (schedule : WitnessSchedule B labels marks)
    {le : S → S → Prop} (hrefl : ∀ F, le F F) {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ j, active F j → active H j) (F : S) (hmarks : 0 < marks)
    (prior : Witnesses labels marks → ℝ) (hp : ∀ z, 0 ≤ prior z) (hmass : ∑ z, prior z = 1)
    (collision : ℝ) (hc : 0 ≤ collision) (hcollision : ObservationCollisionBound prior (active F) collision)
    (r : Nat) (event : B → Prop) :
    let x := runPrefix (schedule.original (active F)) (fun _ => schedule.initial) r
    let y := runPrefix (schedule.simulate le active F) (fun _ => schedule.initial) r
    |(∑ z, prior z * eventProbability event (x z)) - (∑ z, prior z * eventProbability event (y z))| ≤
      min 1 (∑ i ∈ Finset.range r, 2 * Real.sqrt
        ((schedule.batch i).width * ((schedule.batch i).budget : ℝ) * collision)) := by
  apply event_probability_prefix_hybrid (prior_nonneg := hp) (prior_total := hmass)
    (start_unit := fun _ => schedule.initial_unit)
  · intro i z x hx
    rw [schedule.original_norm, hx]
  · intro i z x hx
    rw [schedule.simulate_norm, hx]
  · intro i z x y
    rw [simulate, simulate, (schedule.post_isometry i).dist_eq,
      ((schedule.batch i).applyAnswers_isometry _).dist_eq]
  · exact weighted_stage_dist schedule (le := le) (active := active) hrefl hm F hmarks
      prior hp hmass collision hc hcollision

end WitnessSchedule

end NPOracle
