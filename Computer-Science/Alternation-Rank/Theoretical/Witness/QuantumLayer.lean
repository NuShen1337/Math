import Theoretical.Witness.QuantumLayerModel
import Theoretical.Witness.WitnessSchedule
import Theoretical.Witness.WitnessThreshold
import Theoretical.Quantum.QuantumIntervals
import Theoretical.Quantum.OrderedBitAdversary
import Theoretical.Witness.OracleDiagonal

open scoped BigOperators

namespace NPOracle

namespace WitnessSchedule

open QuantumQuery

variable {B : Type} [Fintype B] {a marks : Nat}

private theorem active_mono {i j : Fin (a + 1)} (h : i ≤ j) (label : Fin a)
    (hi : OrderedWitness.active i label) : OrderedWitness.active j label :=
  hi.trans_le h

private theorem replacement_cut (schedule : WitnessSchedule B a marks)
    (t : Nat) (z : Witnesses a marks) (u : (schedule.batch t).Address) :
    ∃ cut ≤ a + 1, ∀ i : Fin (a + 1),
      ((schedule.batch t).question u).monotoneAnswer (· ≤ ·) OrderedWitness.active i z =
        decide (cut ≤ i.val) :=
  monotone_chain_cut _ fun _ _ h hyes => schedule.replacement_monotone
    (fun h₁ h₂ => h₁.trans h₂) OrderedWitness.active t z u h hyes

private noncomputable def thresholdKey (schedule : WitnessSchedule B a marks)
    (t : Nat) (z : Witnesses a marks) (u : (schedule.batch t).Address) : Fin (a + 2) :=
  ⟨Classical.choose (replacement_cut schedule t z u),
    Nat.lt_succ_of_le (Classical.choose_spec (replacement_cut schedule t z u)).1⟩

private theorem thresholdKey_answer (schedule : WitnessSchedule B a marks)
    (t : Nat) (z : Witnesses a marks) (i : Fin (a + 1)) :
    thresholdAnswer i ∘ thresholdKey schedule t z =
      fun u => ((schedule.batch t).question u).monotoneAnswer (· ≤ ·) OrderedWitness.active i z := by
  funext u
  exact ((Classical.choose_spec (replacement_cut schedule t z u)).2 i).symm

private def emptyLayout (B : Type) : B ≃ BatchBasis Unit B 0 where
  toFun b := (Fin.elim0, Fin.elim0, b)
  invFun b := b.2.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun i => i.elim0) rfl)

private def paidBatch (batch : WitnessBatch B a marks) (key : batch.Address → Fin (a + 2))
    (direct : Bool) : Batch (Fin (a + 2)) B (if direct then 0 else batch.width) :=
  match direct with
  | false => ⟨batch.Address, batch.Workspace, batch.layout, key⟩
  | true => ⟨Unit, B, emptyLayout B, fun _ => 0⟩

omit [Fintype B] in
private theorem apply_empty_batch {Q : Type} (batch : Batch Q B 0) (answer : Q → Bool)
    (x : EuclideanSpace ℂ B) :
    basisRelabel batch.layout.symm (basisPermutation (batchPermutation (answer ∘ batch.key))
      (basisRelabel batch.layout x)) = x := by
  have hperm : batchPermutation (k := 0) (Work := batch.Work) (answer ∘ batch.key) = Equiv.refl _ := by
    apply Equiv.ext
    intro b
    exact Prod.ext rfl (Prod.ext (funext fun i => i.elim0) rfl)
  rw [hperm]
  ext b
  simp only [basisRelabel_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

private theorem simulate_isometry (schedule : WitnessSchedule B a marks) (i : Fin (a + 1))
    (t : Nat) (z : Witnesses a marks) :
    Isometry (schedule.simulate (· ≤ ·) OrderedWitness.active i t z) :=
  (schedule.post_isometry t).comp ((schedule.batch t).applyAnswers_isometry _)

private theorem simulate_zero (schedule : WitnessSchedule B a marks) (i : Fin (a + 1))
    (t : Nat) (z : Witnesses a marks) :
    schedule.simulate (· ≤ ·) OrderedWitness.active i t z 0 = 0 := by
  have hz := schedule.simulate_norm (· ≤ ·) OrderedWitness.active i t z 0
  simpa using hz

/-- Once the hidden marks are sampled, direct membership replacements are
independent of the rank. Absorb their action into the free postprocessing. -/
noncomputable def orderedPlan (schedule : WitnessSchedule B a marks)
    (direct : Nat → Bool) (out : B → Bool) (z : Witnesses a marks) :
    Plan (Fin (a + 2)) B (schedule.paidWidth direct) where
  initial := schedule.initial
  initial_unit := schedule.initial_unit
  batch t := paidBatch (schedule.batch t) (thresholdKey schedule t z) (direct t)
  post t := if direct t then schedule.simulate (· ≤ ·) OrderedWitness.active 0 t z else schedule.post t
  post_isometry t := by
    cases h : direct t
    · simpa only [h, Bool.false_eq_true, ite_false] using schedule.post_isometry t
    · simpa only [h, ite_true] using simulate_isometry schedule 0 t z
  post_zero t := by
    cases h : direct t
    · simpa only [h, Bool.false_eq_true, ite_false] using schedule.post_zero t
    · simpa only [h, ite_true] using simulate_zero schedule 0 t z
  output := out

private noncomputable def linearApplyAnswers (batch : WitnessBatch B a marks)
    (answer : batch.Address → Bool) : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B where
  toFun := batch.applyAnswers answer
  map_add' _ _ := by apply PiLp.ext; intro b; rfl
  map_smul' _ _ := by apply PiLp.ext; intro b; rfl
  norm_map' := batch.applyAnswers_norm answer

/-- If the original gates are complex-linear, absorbing direct membership
replacements leaves the abstract plan's free gates complex-linear as well. -/
theorem orderedPlan_linear_post (schedule : WitnessSchedule B a marks)
    (direct : Nat → Bool) (out : B → Bool) (z : Witnesses a marks)
    (post : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B))
    (hp : ∀ t x, post t x = schedule.post t x) :
    ∃ gates : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B),
      ∀ t x, gates t x = (orderedPlan schedule direct out z).post t x := by
  let gates (t : Nat) := if direct t then
    (post t).comp (linearApplyAnswers (schedule.batch t)
      (fun u => ((schedule.batch t).question u).monotoneAnswer (· ≤ ·) OrderedWitness.active 0 z))
    else post t
  refine ⟨gates, fun t x => ?_⟩
  cases ht : direct t <;> simp [gates, orderedPlan, ht, hp, simulate, linearApplyAnswers]

private theorem orderedPlan_step (schedule : WitnessSchedule B a marks)
    (direct : Nat → Bool) (hdir : schedule.DirectStages direct) (out : B → Bool)
    (z : Witnesses a marks) (t : Nat) (i : Fin (a + 1)) (x : EuclideanSpace ℂ B) :
    (orderedPlan schedule direct out z).step t (thresholdAnswer i) x =
      schedule.simulate (· ≤ ·) OrderedWitness.active i t z x := by
  let batch := schedule.batch t
  change (if direct t then schedule.simulate (· ≤ ·) OrderedWitness.active 0 t z else schedule.post t)
    (basisRelabel (paidBatch batch (thresholdKey schedule t z) (direct t)).layout.symm
      (basisPermutation (batchPermutation (thresholdAnswer i ∘
        (paidBatch batch (thresholdKey schedule t z) (direct t)).key))
        (basisRelabel (paidBatch batch (thresholdKey schedule t z) (direct t)).layout x))) = _
  cases h : direct t
  · simp only [paidBatch, Bool.false_eq_true, ite_false]
    rw [thresholdKey_answer]
    rfl
  · simp only [paidBatch, ite_true]
    have hx := apply_empty_batch (⟨Unit, B, emptyLayout B, fun _ => 0⟩ : Batch (Fin (a + 2)) B 0)
      (thresholdAnswer i) x
    rw [show basisRelabel (emptyLayout B).symm
      (basisPermutation (batchPermutation (thresholdAnswer i ∘ fun _ : Unit => 0))
        (basisRelabel (emptyLayout B) x)) = x from hx]
    have hconstant :
        (fun u => (batch.question u).monotoneAnswer (· ≤ ·) OrderedWitness.active (0 : Fin (a + 1)) z) =
        (fun u => (batch.question u).monotoneAnswer (· ≤ ·) OrderedWitness.active i z) := by
      exact funext fun u => (hdir t h z i u).symm
    unfold simulate
    exact congrArg (fun answer => schedule.post t (batch.applyAnswers answer x)) hconstant

theorem orderedPlan_state (schedule : WitnessSchedule B a marks)
    (direct : Nat → Bool) (hdir : schedule.DirectStages direct) (out : B → Bool)
    (z : Witnesses a marks) (r : Nat) (i : Fin (a + 1)) :
    (orderedPlan schedule direct out z).state r (thresholdAnswer i) =
      runPrefix (schedule.simulate (· ≤ ·) OrderedWitness.active i) (fun _ => schedule.initial) r z := by
  induction r with
  | zero => rfl
  | succ t ih =>
    change (orderedPlan schedule direct out z).step t (thresholdAnswer i)
      ((orderedPlan schedule direct out z).state t (thresholdAnswer i)) = _
    rw [orderedPlan_step schedule direct hdir, ih]
    rfl

theorem orderedPlan_success (schedule : WitnessSchedule B a marks)
    (direct : Nat → Bool) (hdir : schedule.DirectStages direct) (out : B → Bool)
    (r : Nat) (hmarks : 0 < marks) (p : ℝ) (i : Fin (a + 1))
    (hs : p + schedule.replacementLoss r ≤ ∑ z, uniformPrior _ z * schedule.orderedSuccess r out i z) :
    p ≤ ∑ z, uniformPrior _ z *
      eventProbability (fun b => out b = parityLabel i)
        ((orderedPlan schedule direct out z).state r (thresholdAnswer i)) := by
  simp only [orderedPlan_state schedule direct hdir]
  have he := schedule.event_error (le := (· ≤ ·)) (fun _ => le_rfl)
    (active := OrderedWitness.active) active_mono i hmarks r (fun b => out b = parityLabel i)
  change |(∑ z, uniformPrior _ z * schedule.orderedSuccess r out i z) - _| ≤
    min 1 (schedule.replacementLoss r) at he
  have hdiff := ((le_abs_self _).trans he).trans (min_le_right _ _)
  linarith only [hs, hdiff]

/-- M3 and UQ6 together bound the worst-input success probability of a
genuine hidden-witness schedule, after averaging over the hidden marks. -/
theorem hidden_quantum_interval_lower (schedule : WitnessSchedule B a marks)
    (direct : Nat → Bool) (hdir : schedule.DirectStages direct) (out : B → Bool)
    (r : Nat) (hr : 0 < r) (hmarks : 0 < marks) (γ : ℝ) (hγ : 0 < γ)
    (hs : ∀ i, (1 / 2 + γ) + schedule.replacementLoss r ≤
      ∑ z, uniformPrior _ z * schedule.orderedSuccess r out i z) :
    a + 1 < 2 * (∏ t ∈ Finset.range r, intervalParts r (schedule.paidWidth direct t) γ) := by
  let _ : Nonempty (Witnesses a marks) := ⟨fun _ => ⟨0, hmarks⟩⟩
  exact fixed_round_mixture_lower (orderedPlan schedule direct out) (uniformPrior _)
    uniformPrior_nonneg (uniformPrior_total _) hγ hr
    (fun i => orderedPlan_success schedule direct hdir out r hmarks _ i (hs i))

/-- The UQ7 adversary bound after hidden-witness replacement. Direct
membership stages have zero width in this bound. -/
theorem hidden_quantum_adversary_lower (schedule : WitnessSchedule B a marks)
    (direct : Nat → Bool) (hdir : schedule.DirectStages direct) (out : B → Bool)
    (r : Nat) (hmarks : 0 < marks) (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hs : ∀ i, (1 - ε) + schedule.replacementLoss r ≤
      ∑ z, uniformPrior _ z * schedule.orderedSuccess r out i z) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * OrderedAdversary.initialWeight a / (2 * (Real.pi + 1)) ≤
      ∑ t ∈ Finset.range r, (Nat.clog 2 (schedule.paidWidth direct t + 1) : ℝ) := by
  let _ : Nonempty (Witnesses a marks) := ⟨fun _ => ⟨0, hmarks⟩⟩
  exact OrderedAdversary.bit_mixture_adversary_lower (orderedPlan schedule direct out) (uniformPrior _)
    uniformPrior_nonneg (uniformPrior_total _) ε hε hhalf
    (fun i => orderedPlan_success schedule direct hdir out r hmarks _ i (hs i))

end WitnessSchedule

namespace WitnessSchedule

open QuantumQuery

/-- Hidden-mark replacement followed by the adversary bound for a mixture
whose branch label can determine the entire schedule. -/
theorem hidden_quantum_variable_schedule_lower {S : Type} [Fintype S]
    {B : S → Type} [∀ s, Fintype (B s)] {a marks : Nat}
    (schedule : ∀ s, WitnessSchedule (B s) a marks)
    (direct : S → Nat → Bool) (hdir : ∀ s, (schedule s).DirectStages (direct s))
    (out : ∀ s, B s → Bool) (r : S → Nat) (hmarks : 0 < marks)
    (prior : S → ℝ) (hp : ∀ s, 0 ≤ prior s) (hprior : ∑ s, prior s = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hs : ∀ i, (1 - ε) + (∑ s, prior s * (schedule s).replacementLoss (r s)) ≤
      ∑ s, prior s * ∑ z, uniformPrior _ z * (schedule s).orderedSuccess (r s) (out s) i z) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * OrderedAdversary.initialWeight a / (2 * (Real.pi + 1)) ≤
      ∑ s, prior s * ∑ t ∈ Finset.range (r s),
        (Nat.clog 2 ((schedule s).paidWidth (direct s) t + 1) : ℝ) := by
  let W := Witnesses a marks
  let _ : Nonempty W := ⟨fun _ => ⟨0, hmarks⟩⟩
  let weight (sz : S × W) := prior sz.1 * uniformPrior W sz.2
  have hw (sz : S × W) : 0 ≤ weight sz := mul_nonneg (hp _) (uniformPrior_nonneg _)
  have hweight : ∑ sz, weight sz = 1 := by
    simp [weight, Fintype.sum_prod_type, ← Finset.mul_sum, uniformPrior_total W, hprior]
  have hterminal (i : Fin (a + 1)) : 1 - ε ≤
      ∑ sz : S × W, weight sz *
        eventProbability (fun b => out sz.1 b = parityLabel i)
          ((orderedPlan (schedule sz.1) (direct sz.1) (out sz.1) sz.2).state
            (r sz.1) (thresholdAnswer i)) := by
    have perSeed (s : S) :
        (∑ z : W, uniformPrior W z * (schedule s).orderedSuccess (r s) (out s) i z) -
          (schedule s).replacementLoss (r s) ≤
        ∑ z : W, uniformPrior W z *
          eventProbability (fun b => out s b = parityLabel i)
            ((orderedPlan (schedule s) (direct s) (out s) z).state (r s) (thresholdAnswer i)) :=
      orderedPlan_success (schedule s) (direct s) (hdir s) (out s) (r s) hmarks _ i (sub_add_cancel _ _).le
    have avg := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
      mul_le_mul_of_nonneg_left (perSeed s) (hp s)
    simp only [mul_sub, Finset.sum_sub_distrib] at avg
    simp only [Fintype.sum_prod_type, weight, mul_assoc, ← Finset.mul_sum]
    linarith only [hs i, avg]
  have lower := OrderedAdversary.bit_mixture_variable_schedule_lower
    (B := fun sz : S × W => B sz.1) (fun sz => r sz.1)
    (fun sz => (schedule sz.1).paidWidth (direct sz.1))
    (fun sz => orderedPlan (schedule sz.1) (direct sz.1) (out sz.1) sz.2)
    weight hw hweight ε hε hhalf hterminal
  have hsum (v : ℝ) : ∑ z : W, uniformPrior W z * v = v := by
    rw [← Finset.sum_mul, uniformPrior_total W, one_mul]
  refine lower.trans_eq ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  simp only [weight, mul_assoc]
  rw [← Finset.mul_sum]
  let cost : ℝ := ∑ t ∈ Finset.range (r s),
    (Nat.clog 2 ((schedule s).paidWidth (direct s) t + 1) : ℝ)
  change prior s * (∑ z : W, uniformPrior W z * cost) = prior s * cost
  exact congrArg (prior s * ·) (hsum cost)

end WitnessSchedule

namespace OracleDiagonal

open QuantumQuery

/-- A single oracle preserves arbitrarily late failures of all length-local
clocked quantum trials with a faithful hidden-layer interpretation. -/
theorem quantum_hidden_layer_diagonal
    (family : TrialFamily) (Basis : Nat → Nat → Type) [∀ m q, Fintype (Basis m q)]
    (stages : Nat → Nat → Nat) (direct : Nat → Nat → Nat → Bool)
    (schedule : ∀ m q, Oracle → WitnessSchedule (Basis m q) (2 ^ q - 1) (2 ^ (4 * q)))
    (output : ∀ m q, Oracle → Basis m q → Bool)
    (hdirect : ∀ m q bg, (schedule m q bg).DirectStages (direct m q))
    (hfaithful : ∀ m q bg i z,
      family.score m q (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
        (schedule m q bg).orderedSuccess (stages m q) (output m q bg) i z)
    (target γ : ℝ) (hγ : 0 < γ)
    (hsmall : ∀ m floor bg, ∃ q > floor,
      0 < stages m q ∧ (1 / 2 + γ) + (schedule m q bg).replacementLoss (stages m q) ≤ target ∧
      2 * (∏ t ∈ Finset.range (stages m q),
        intervalParts (stages m q) ((schedule m q bg).paidWidth (direct m q) t) γ) ≤ 2 ^ q) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, family.score m q O < target := by
  apply length_local_diagonal
  intro m floor bg
  obtain ⟨q, hq, hr, hloss, hsize⟩ := hsmall m floor bg
  let a := 2 ^ q - 1
  have hbad : ∃ (i : Fin (a + 1)) (z : Witnesses a (2 ^ (4 * q))),
      family.score m q (install q bg (witnessPayload q (OrderedWitness.active i) z)) < target := by
    by_contra! hnone
    have hmarks := Nat.two_pow_pos (4 * q)
    let _ : Nonempty (Witnesses a (2 ^ (4 * q))) := ⟨fun _ => ⟨0, hmarks⟩⟩
    have hs (i : Fin (a + 1)) :
        (1 / 2 + γ) + (schedule m q bg).replacementLoss (stages m q) ≤
          ∑ z, uniformPrior _ z * (schedule m q bg).orderedSuccess (stages m q) (output m q bg) i z := by
      refine hloss.trans ?_
      calc
        _ = ∑ z : Witnesses a (2 ^ (4 * q)), uniformPrior _ z * target := by
          rw [← Finset.sum_mul, uniformPrior_total _, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          ((hfaithful m q bg i z) ▸ hnone i z) (uniformPrior_nonneg z)
    have hstrict := (schedule m q bg).hidden_quantum_interval_lower (direct m q)
      (hdirect m q bg) (output m q bg) (stages m q) hr hmarks γ hγ hs
    have hlen : a + 1 = 2 ^ q := Nat.sub_add_cancel (Nat.two_pow_pos q)
    exact (hlen ▸ hstrict).not_ge hsize
  obtain ⟨i, z, hfail⟩ := hbad
  exact ⟨q, hq, install q bg (witnessPayload q (OrderedWitness.active i) z),
    install_preserves_prefix hq bg _, hfail⟩

end OracleDiagonal

end NPOracle
