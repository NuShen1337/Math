import Theoretical.Quantum.FiniteSchedulePurification
import Theoretical.Quantum.PosetQueryEquivalence
import Theoretical.Witness.QuantumLayer

open scoped BigOperators

namespace NPOracle.WitnessSchedule

open QuantumQuery OrderedGramSDP

variable {B S : Type} [Fintype B] [PartialOrder S] {labels marks : Nat}

private def emptyLayout (B : Type) : B ≃ BatchBasis Unit B 0 where
  toFun b := (Fin.elim0, Fin.elim0, b)
  invFun b := b.2.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun i => i.elim0) rfl)

private def encodedBatch {a : Nat} (b : WitnessBatch B labels marks)
    (key : b.Address → Fin (a + 2)) (direct : Bool) :
    Batch (Fin (a + 2)) B (if direct then 0 else b.width) :=
  match direct with
  | false => ⟨b.Address, b.Workspace, b.layout, key⟩
  | true => ⟨Unit, B, emptyLayout B, fun _ => 0⟩

omit [Fintype B] in
private theorem empty_batch_state {a : Nat} (i : Fin (a + 1)) (x : EuclideanSpace ℂ B) :
    (⟨Unit, B, emptyLayout B, fun _ => 0⟩ : Batch (Fin (a + 2)) B 0).bitState (thresholdAnswer i) x = x := by
  have hperm : batchPermutation (k := 0) (Work := B) (thresholdAnswer i ∘ fun _ : Unit => 0) =
      Equiv.refl _ := by
    apply Equiv.ext
    intro b
    exact Prod.ext rfl (Prod.ext (funext fun j => j.elim0) rfl)
  change basisRelabel (emptyLayout B).symm
    (basisPermutation (batchPermutation (thresholdAnswer i ∘ fun _ : Unit => 0)) (basisRelabel (emptyLayout B) x)) = x
  rw [hperm]
  apply PiLp.ext
  intro b
  rfl

omit [Fintype B] in
private theorem encoded_batch_state {a : Nat} (b : WitnessBatch B labels marks)
    (key : b.Address → Fin (a + 2)) (direct : Bool) (i : Fin (a + 1)) (x : EuclideanSpace ℂ B) :
    (encodedBatch b key direct).bitState (thresholdAnswer i) x =
    if direct then x else b.applyAnswers (thresholdAnswer i ∘ key) x := by
  cases direct
  · rfl
  · exact empty_batch_state i x

private noncomputable def answerGate (b : WitnessBatch B labels marks) (f : b.Address → Bool) :
    EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B where
  toFun := b.applyAnswers f
  map_add' _ _ := by apply PiLp.ext; intro x; rfl
  map_smul' _ _ := by apply PiLp.ext; intro x; rfl
  norm_map' := b.applyAnswers_norm f

private theorem obtain_threshold_cut {a : Nat} (chain : Fin (a + 1) → S) (hc : Monotone chain)
    (schedule : WitnessSchedule B labels marks) (active : S → Fin labels → Prop)
    (t : Nat) (z : Witnesses labels marks) (u : (schedule.batch t).Address) :
    ∃ c : Fin (a + 2), ∀ i,
      thresholdAnswer i c = ((schedule.batch t).question u).monotoneAnswer (· ≤ ·) active (chain i) z := by
  obtain ⟨cut, hcut, h⟩ := monotone_chain_cut
    (fun i => ((schedule.batch t).question u).monotoneAnswer (· ≤ ·) active (chain i) z)
    (fun _ _ hij => schedule.replacement_monotone (le := (· ≤ ·)) (fun h₁ h₂ => le_trans h₁ h₂)
      active t z u (hc hij))
  exact ⟨⟨cut, Nat.lt_succ_of_le hcut⟩, fun i => (h i).symm⟩

private theorem xor_fixed_eq_iff (flip b c : Bool) :
    Bool.xor flip b = c ↔ b = Bool.xor flip c := by
  cases flip <;> cases b <;> cases c <;> decide

/-- M4 on a finite partially ordered family. The simulation only needs a
maximum alternating chain, and quantum membership stages become free gates. -/
theorem poset_minimax_transfer [Fintype S] [OrderBot S]
    (g : S → Bool) (active : S → Fin labels → Prop)
    (hm : ∀ ⦃F H⦄, F ≤ H → ∀ i, active F i → active H i)
    (schedule : WitnessSchedule B labels marks) (direct : Nat → Bool) (out : B → Bool)
    (r : Nat) (hmarks : 0 < marks) (p : ℝ)
    (hdir : ∀ t < r, direct t = true → ∀ u,
      ∃ addr, (schedule.batch t).question u = WitnessQuestion.member addr)
    (post : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B))
    (hpost : ∀ t x, post t x = schedule.post t x)
    (hs : ∀ F : S, p ≤ ∑ z, uniformPrior _ z *
      eventProbability (fun b => out b = g F)
        (runPrefix (schedule.original (active F)) (fun _ => schedule.initial) r z)) :
    LinearBitAchieves (posetAlternationDegree g) (schedule.paidWidth direct) r
      (p - schedule.replacementLoss r) := by
  classical
  let a := posetAlternationDegree g
  let W := Witnesses labels marks
  let _ : Nonempty W := ⟨fun _ => ⟨0, hmarks⟩⟩
  obtain ⟨chain, _, hmono, hlabel⟩ := poset_maximal_alternating_chain g
  let answer (t : Nat) (z : W) (i : Fin (a + 1)) (u : (schedule.batch t).Address) :=
    ((schedule.batch t).question u).monotoneAnswer (· ≤ ·) active (chain i) z
  let cut (t : Nat) (z : W) (u : (schedule.batch t).Address) :=
    (obtain_threshold_cut chain hmono.monotone schedule active t z u).choose
  have hcut (t : Nat) (z : W) (i : Fin (a + 1)) : thresholdAnswer i ∘ cut t z = answer t z i :=
    funext fun u => (obtain_threshold_cut chain hmono.monotone schedule active t z u).choose_spec i
  have hfree (t : Nat) (ht : t < r) (hd : direct t = true) (z : W) (i : Fin (a + 1)) :
      answer t z 0 = answer t z i := by
    funext u
    obtain ⟨addr, hu⟩ := hdir t ht hd u
    change ((schedule.batch t).question u).monotoneAnswer (· ≤ ·) active (chain 0) z =
      ((schedule.batch t).question u).monotoneAnswer (· ≤ ·) active (chain i) z
    rw [hu]
    rfl
  let gate (z : W) (t : Nat) := if direct t then
    (post t).comp (answerGate (schedule.batch t) (answer t z 0))
    else post t
  let P (z : W) : Plan (Fin (a + 2)) B (schedule.paidWidth direct) :=
    { initial := schedule.initial
      initial_unit := schedule.initial_unit
      batch t := encodedBatch (schedule.batch t) (cut t z) (direct t)
      post := fun t x => gate z t x
      post_isometry t := (gate z t).isometry
      post_zero t := (gate z t).map_zero
      output b := Bool.xor (g ⊥) (out b) }
  have hstep (z : W) (t : Nat) (ht : t < r) (i : Fin (a + 1)) (x : EuclideanSpace ℂ B) :
      (P z).step t (thresholdAnswer i) x = schedule.simulate (· ≤ ·) active (chain i) t z x := by
    cases hd : direct t
    · change gate z t ((encodedBatch (schedule.batch t) (cut t z) (direct t)).bitState (thresholdAnswer i) x) =
        schedule.post t ((schedule.batch t).applyAnswers (answer t z i) x)
      rw [encoded_batch_state, hcut]
      simp only [gate, hd, Bool.false_eq_true, ite_false, hpost]
    · change gate z t ((encodedBatch (schedule.batch t) (cut t z) (direct t)).bitState (thresholdAnswer i) x) =
        schedule.post t ((schedule.batch t).applyAnswers (answer t z i) x)
      rw [encoded_batch_state]
      simp only [gate, hd, ite_true]
      change post t ((schedule.batch t).applyAnswers (answer t z 0) x) = _
      rw [hpost, hfree t ht hd]
  have hstate (z : W) (i : Fin (a + 1)) (t : Nat) (ht : t ≤ r) :
      (P z).state t (thresholdAnswer i) =
        runPrefix (schedule.simulate (· ≤ ·) active (chain i)) (fun _ => schedule.initial) t z := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht' : t < r := ht
      change (P z).step t (thresholdAnswer i) ((P z).state t (thresholdAnswer i)) = _
      rw [hstep z t ht', ih ht'.le]
      rfl
  obtain ⟨D, fD, Q, ⟨Qgate, hQgate⟩, hQ⟩ :=
    purify_finite_bit_schedules (B := fun _ : W => B) (fun _ => r) (fun _ => schedule.paidWidth direct)
      (fun _ => le_rfl) (fun _ _ _ => le_rfl) P gate (fun _ _ _ _ => rfl)
      (uniformPrior W) uniformPrior_nonneg (uniformPrior_total W)
  refine ⟨D, fD, Q, ⟨Qgate, fun t _ x => hQgate t x⟩, fun i => ?_⟩
  rw [hQ i (parityLabel i)]
  have hevent (z : W) : (fun b => (P z).output b = parityLabel i) = (fun b => out b = g (chain i)) := by
    funext b
    apply propext
    change Bool.xor (g ⊥) (out b) = parityLabel i ↔ out b = g (chain i)
    rw [hlabel i]
    exact xor_fixed_eq_iff _ _ _
  simp only [hevent, hstate _ _ _ le_rfl]
  have herror := schedule.event_error (le := (· ≤ ·)) (active := active) (fun _ => le_rfl)
    (fun {F H} h j hj => hm h j hj) (chain i) hmarks r (fun b => out b = g (chain i))
  have hdiff := (le_abs_self _).trans (herror.trans (min_le_right _ _))
  have hsi := hs (chain i)
  change _ ≤ schedule.replacementLoss r at hdiff
  linarith only [hsi, hdiff]

end NPOracle.WitnessSchedule
