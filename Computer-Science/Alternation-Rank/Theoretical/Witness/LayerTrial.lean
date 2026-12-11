import Theoretical.Witness.LayerTrialModel
import Theoretical.Witness.QuantumLayer
import Theoretical.Witness.LayerQuery
import Theoretical.Witness.OrderedLayer

open scoped BigOperators

namespace NPOracle

namespace OracleDiagonal

namespace LayerTrial

variable {B : Type} [Fintype B]

private theorem state_local (trial : LayerTrial B) {t : Nat} (ht : t ≤ trial.stages) :
    LengthLocal trial.clock (trial.state t) := by
  intro left right he
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep : t < trial.stages := ht
    have ha : (fun u => ((trial.batch t).question u).answer left) =
        fun u => ((trial.batch t).question u).answer right := by
      funext u
      exact ((trial.batch t).question u).answer_length_local left right fun w hw =>
        he w (hw.trans (trial.local_queries t hstep u))
    change trial.step t left (trial.state t left) = trial.step t right (trial.state t right)
    rw [ih hstep.le]
    unfold step
    exact congrArg (fun answer => trial.post t (basisRelabel (trial.batch t).layout.symm
      (basisPermutation (batchPermutation answer) (basisRelabel (trial.batch t).layout
        (trial.state t right))))) ha

theorem score_local (trial : LayerTrial B) (q : Nat) :
    LengthLocal (max trial.clock (6 * q + 1)) (trial.score q) := by
  intro left right he
  have hs := trial.state_local (le_refl _) left right fun w hw => he w (hw.trans (le_max_left _ _))
  have hl := orderedLayerLabel_local q left right fun w hw => he w (hw.trans (le_max_right _ _))
  simp only [score, hs, hl]

private noncomputable def compile (trial : LayerTrial B) (q : Nat) (bg : Oracle) :
    WitnessSchedule B (2 ^ q - 1) (2 ^ (4 * q)) where
  initial := trial.initial
  initial_unit := trial.initial_unit
  batch t :=
    let batch := trial.batch t
    { Address := batch.Label
      Workspace := batch.Work
      width := batch.width
      layout := batch.layout
      question := fun u => (batch.question u).compile q bg
      budget := batch.budget
      bounded := fun u => ((batch.question u).compile_cost q bg).trans (batch.bounded u) }
  post := trial.post
  post_isometry := trial.post_isometry
  post_zero := trial.post_zero

private theorem compile_direct (trial : LayerTrial B) (q : Nat) (bg : Oracle) :
    (trial.compile q bg).DirectStages trial.direct := by
  intro t ht z i u
  obtain ⟨w, hw⟩ := trial.members t ht u
  change (((trial.batch t).question u).compile q bg).monotoneAnswer (· ≤ ·)
    OrderedWitness.active i z = (((trial.batch t).question u).compile q bg).monotoneAnswer (· ≤ ·)
      OrderedWitness.active 0 z
  rw [hw]
  exact LayerQuery.compile_member_independent q bg w z i

private theorem compile_state (trial : LayerTrial B) (q : Nat) (bg : Oracle)
    (active : Fin (2 ^ q - 1) → Prop) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) (t : Nat) :
    trial.state t (install q bg (witnessPayload q active z)) =
      runPrefix ((trial.compile q bg).original active) (fun _ => trial.initial) t z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change trial.step t _ (trial.state t _) = (trial.compile q bg).original active t z _
    rw [ih]
    have ha : (fun u => (((trial.batch t).question u).compile q bg).answer active z) =
        fun u => ((trial.batch t).question u).answer (install q bg (witnessPayload q active z)) :=
      funext fun u => ((trial.batch t).question u).compile_answer q bg active z
    simp only [step, WitnessSchedule.original, compile, WitnessBatch.applyAnswers, ha]

private theorem score_installed (trial : LayerTrial B) (q : Nat) (bg : Oracle)
    (i : Fin ((2 ^ q - 1) + 1)) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
    trial.score q (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
      (trial.compile q bg).orderedSuccess trial.stages trial.output i z := by
  simp only [score, orderedLayerLabel_installed, compile_state, WitnessSchedule.orderedSuccess]
  rfl

/-- The adversary cost uses only the verifier batches. Direct queries
still contribute to the replacement loss in the hypothesis. -/
theorem installed_lower (trial : LayerTrial B) (q : Nat) (bg : Oracle)
    (ε : ℝ) (hε : 0 ≤ ε) (half : ε ≤ 1/2)
    (h : ∀ i : Fin ((2^q-1)+1), (1-ε) + trial.replacementLoss q ≤
      ∑ z : Witnesses (2^q-1) (2^(4*q)), uniformPrior _ z *
        trial.score q (install q bg (witnessPayload q (OrderedWitness.active i) z))) :
    (1-2*Real.sqrt (ε*(1-ε))) * OrderedAdversary.initialWeight (2^q-1) /
      (2*(Real.pi+1)) ≤ ∑ t ∈ Finset.range trial.stages,
        (Nat.clog 2 (trial.paidWidth t + 1) : ℝ) := by
  refine (trial.compile q bg).hidden_quantum_adversary_lower trial.direct
    (trial.compile_direct q bg) trial.output trial.stages (Nat.two_pow_pos _) ε hε half ?_
  intro i
  have avg := h i
  simp only [score_installed] at avg
  exact avg

end LayerTrial

open QuantumQuery

/-- The raw clocked trial model supplies its own length locality and layer
simulation. The remaining hypothesis is the numerical resource separation. -/
theorem clocked_quantum_layer_separation (Basis : Nat → Nat → Type) [∀ m q, Fintype (Basis m q)]
    (trials : ∀ m q, LayerTrial (Basis m q)) (target γ : ℝ) (hγ : 0 < γ)
    (hsmall : ∀ m floor, ∃ q > floor,
      0 < (trials m q).stages ∧ (1 / 2 + γ) + (trials m q).replacementLoss q ≤ target ∧
      2 * (∏ t ∈ Finset.range (trials m q).stages,
        intervalParts (trials m q).stages ((trials m q).paidWidth t) γ) ≤ 2 ^ q) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, (trials m q).score q O < target := by
  let family : TrialFamily := {
    clock := fun m q => max (trials m q).clock (6 * q + 1)
    score := fun m q => (trials m q).score q
    local_score := fun m q => (trials m q).score_local q }
  exact quantum_hidden_layer_diagonal family Basis (fun m q => (trials m q).stages)
    (fun m q => (trials m q).direct) (fun m q bg => (trials m q).compile q bg)
    (fun m q _ => (trials m q).output) (fun m q bg => (trials m q).compile_direct q bg)
    (fun m q bg => (trials m q).score_installed q bg) target γ hγ (fun m floor _ => hsmall m floor)

/-- A clocked family whose paid schedules violate the adversary inequality
has arbitrarily late failures on a single Boolean oracle. -/
theorem clocked_quantum_adversary_separation
    (Basis : Nat → Nat → Type) [∀ m q, Fintype (Basis m q)]
    (trials : ∀ m q, LayerTrial (Basis m q)) (target ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ m floor, ∃ q > floor,
      (1 - ε) + (trials m q).replacementLoss q ≤ target ∧
      (∑ t ∈ Finset.range (trials m q).stages, (Nat.clog 2 ((trials m q).paidWidth t + 1) : ℝ)) <
        (1 - 2 * Real.sqrt (ε * (1 - ε))) * OrderedAdversary.initialWeight (2 ^ q - 1) /
          (2 * (Real.pi + 1))) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, (trials m q).score q O < target := by
  let family : TrialFamily := {
    clock := fun m q => max (trials m q).clock (6 * q + 1)
    score := fun m q => (trials m q).score q
    local_score := fun m q => (trials m q).score_local q }
  change ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, family.score m q O < target
  apply length_local_diagonal
  intro m floor bg
  obtain ⟨q, hq, hloss, hsmall⟩ := hsmall m floor
  let trial := trials m q
  let schedule := trial.compile q bg
  let a := 2 ^ q - 1
  have hbad : ∃ (i : Fin (a + 1)) (z : Witnesses a (2 ^ (4 * q))),
      trial.score q (install q bg (witnessPayload q (OrderedWitness.active i) z)) < target := by
    by_contra! hall
    have hm := Nat.two_pow_pos (4 * q)
    let _ : Nonempty (Witnesses a (2 ^ (4 * q))) := ⟨fun _ => ⟨0, hm⟩⟩
    have hs (i : Fin (a + 1)) :
        (1 - ε) + schedule.replacementLoss trial.stages ≤
          ∑ z, uniformPrior _ z * schedule.orderedSuccess trial.stages trial.output i z := by
      refine hloss.trans ?_
      calc
        _ = ∑ z : Witnesses a (2 ^ (4 * q)), uniformPrior _ z * target := by
          rw [← Finset.sum_mul, uniformPrior_total _, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          ((trial.score_installed q bg i z) ▸ hall i z) (uniformPrior_nonneg z)
    exact hsmall.not_ge (schedule.hidden_quantum_adversary_lower trial.direct
      (trial.compile_direct q bg) trial.output trial.stages hm ε hε hhalf hs)
  obtain ⟨i, z, hfail⟩ := hbad
  exact ⟨q, hq, install q bg (witnessPayload q (OrderedWitness.active i) z),
    install_preserves_prefix hq bg _, hfail⟩

/-- The oracle is shared by all branches of a randomized trial. Resource
bounds use the expected replacement loss and the expected adversary cost. -/
theorem clocked_randomized_quantum_adversary_separation
    (Seed : Nat → Nat → Type) [∀ m q, Fintype (Seed m q)]
    (Basis : ∀ m q, Seed m q → Type) [∀ m q s, Fintype (Basis m q s)]
    (trials : ∀ m q s, LayerTrial (Basis m q s)) (prior : ∀ m q, Seed m q → ℝ)
    (hp : ∀ m q s, 0 ≤ prior m q s) (hprior : ∀ m q, ∑ s, prior m q s = 1)
    (target ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ m floor, ∃ q > floor,
      (1 - ε) + (∑ s, prior m q s * (trials m q s).replacementLoss q) ≤ target ∧
      (∑ s, prior m q s * ∑ t ∈ Finset.range (trials m q s).stages,
        (Nat.clog 2 ((trials m q s).paidWidth t + 1) : ℝ)) <
        (1 - 2 * Real.sqrt (ε * (1 - ε))) * OrderedAdversary.initialWeight (2 ^ q - 1) /
          (2 * (Real.pi + 1))) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, mixedTrialScore (prior m q) (trials m q) q O < target := by
  let family : TrialFamily := {
    clock := fun m q => Finset.univ.sup (fun s => max (trials m q s).clock (6 * q + 1))
    score := fun m q => mixedTrialScore (prior m q) (trials m q) q
    local_score := fun m q left right he => by
      apply Finset.sum_congr rfl
      intro s hs
      have hb := Finset.le_sup (f := fun s => max (trials m q s).clock (6 * q + 1)) hs
      rw [(trials m q s).score_local q left right fun w hw => he w (hw.trans hb)] }
  change ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, family.score m q O < target
  apply length_local_diagonal
  intro m floor bg
  obtain ⟨q, hq, hloss, hsmall⟩ := hsmall m floor
  let trial := trials m q
  let schedule (s : Seed m q) := (trial s).compile q bg
  let a := 2 ^ q - 1
  let W := Witnesses a (2 ^ (4 * q))
  have hmarks := Nat.two_pow_pos (4 * q)
  let _ : Nonempty W := ⟨fun _ => ⟨0, hmarks⟩⟩
  have hbad : ∃ (i : Fin (a + 1)) (z : W),
      mixedTrialScore (prior m q) trial q (install q bg (witnessPayload q (OrderedWitness.active i) z)) <
        target := by
    by_contra! hall
    have hs (i : Fin (a + 1)) :
        (1 - ε) + (∑ s, prior m q s * (schedule s).replacementLoss (trial s).stages) ≤
          ∑ s, prior m q s * ∑ z, uniformPrior W z *
            (schedule s).orderedSuccess (trial s).stages (trial s).output i z := by
      refine hloss.trans ?_
      calc
        _ = ∑ z : W, uniformPrior W z * target := by
          rw [← Finset.sum_mul, uniformPrior_total W, one_mul]
        _ ≤ ∑ z : W, uniformPrior W z *
            mixedTrialScore (prior m q) trial q (install q bg (witnessPayload q (OrderedWitness.active i) z)) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hall i z) (uniformPrior_nonneg z)
        _ = _ := by
          simp only [mixedTrialScore, LayerTrial.score_installed, schedule, Finset.mul_sum,
            mul_left_comm (uniformPrior W _)]
          exact Finset.sum_comm
    exact hsmall.not_ge (WitnessSchedule.hidden_quantum_variable_schedule_lower schedule
      (fun s => (trial s).direct) (fun s => (trial s).compile_direct q bg)
      (fun s => (trial s).output) (fun s => (trial s).stages) hmarks
      (prior m q) (hp m q) (hprior m q) ε hε hhalf hs)
  obtain ⟨i, z, hfail⟩ := hbad
  exact ⟨q, hq, install q bg (witnessPayload q (OrderedWitness.active i) z),
    install_preserves_prefix hq bg _, hfail⟩

end OracleDiagonal

end NPOracle
