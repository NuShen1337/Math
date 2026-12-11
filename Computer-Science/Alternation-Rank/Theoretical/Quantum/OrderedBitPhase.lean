import Theoretical.Quantum.OrderedAdversaryModel
import Theoretical.Quantum.ResponseHadamard
import Theoretical.Quantum.QuantumIntervals

namespace NPOracle

open QuantumQuery OrderedAdversary

variable {B : Type} [Fintype B] {a : Nat} {width : Nat → Nat}

/-- A fixed-schedule ordered bit-query computation with linear isometric
inter-query gates has a phase plan with the same final state on each rank. -/
theorem ordered_bit_plan_phase_form (P : Plan (Fin (a + 2)) B width) (rounds : Nat)
    (post : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B))
    (hpost : ∀ t < rounds, ∀ x, post t x = P.post t x) :
    ∃ Q : PhasePlan B a width, ∀ i, Q.state rounds i = P.state rounds (thresholdAnswer i) := by
  classical
  let U (t : Nat) := Classical.choose ((P.batch t).response_conjugacy)
  let frame (t : Nat) :=
    if t < rounds then U t else LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ B)
  let Q : PhasePlan B a width :=
    { initial := frame 0 P.initial
      unit_initial := ((frame 0).norm_map P.initial).trans P.initial_unit
      cuts t := (P.batch t).thresholdCuts
      bounded t b := ((P.batch t).thresholdCuts_length b).le
      post t := (frame (t + 1)).toLinearIsometry.comp ((post t).comp (frame t).symm.toLinearIsometry) }
  have hstate (i : Fin (a + 1)) (t : Nat) (ht : t ≤ rounds) :
      Q.state t i = frame t (P.state t (thresholdAnswer i)) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hprev : t < rounds := ht
      let before := P.state t (thresholdAnswer i)
      let batch := P.batch t
      let bit := batch.bitState (thresholdAnswer i) before
      have hphase : frame t bit = phaseState (fun b => batchPhaseWord (Q.cuts t b) i) (frame t before) := by
        have h := Classical.choose_spec ((P.batch t).response_conjugacy) (thresholdAnswer i) before
        rw [funext ((P.batch t).responsePhase_threshold i)] at h
        simpa only [frame, ite_eq_left hprev, U, bit, batch, Q] using h
      change Q.post t (phaseState (fun b => batchPhaseWord (Q.cuts t b) i) (Q.state t i)) =
        frame (t + 1) (P.state (t + 1) (thresholdAnswer i))
      rw [ih hprev.le, ← hphase]
      change frame (t + 1) (post t ((frame t).symm (frame t bit))) =
        frame (t + 1) (P.post t bit)
      rw [LinearIsometryEquiv.symm_apply_apply, hpost t hprev]
  exact ⟨Q, fun i => by simpa only [frame, ite_eq_right (Nat.lt_irrefl rounds),
    LinearIsometryEquiv.coe_refl, id_eq] using hstate i rounds le_rfl⟩

/-- The twisted-cycle lower bound applies directly to a batch of bit queries
in the ordered threshold model. The final isometry may be any that fixes zero. -/
theorem bounded_error_ordered_bit_queries (P : Plan (Fin (a + 2)) B width)
    (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hc : ∀ i, 1 - ε ≤ eventProbability (fun b => P.output b = parityLabel i)
      (P.state 1 (thresholdAnswer i))) :
    ((2 * ((a + 1) / 2) : Nat) : ℝ) * (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 ≤ width 0 := by
  let batch := P.batch 0
  obtain ⟨U, hU⟩ := batch.response_conjugacy
  let post := P.post 0 ∘ U.symm
  have hstate (i : Fin (a + 1)) :
      post (phaseState (fun b => batchPhaseWord (batch.thresholdCuts b) i) (U P.initial)) =
        P.state 1 (thresholdAnswer i) := by
    have h := hU (thresholdAnswer i) P.initial
    rw [funext (batch.responsePhase_threshold i)] at h
    rw [← h]
    simp only [post, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    rfl
  apply bounded_error_ordered_phase_queries batch.thresholdCuts (width 0)
    (fun b => (batch.thresholdCuts_length b).le) (U P.initial) ((U.norm_map _).trans P.initial_unit) post
    ((P.post_isometry 0).comp U.symm.isometry) (by simp [post, P.post_zero])
    (fun b => P.output b = true) ε hε hhalf
  intro i
  dsimp only
  rw [hstate]
  cases hi : parityLabel i
  · have hs := hc i
    rw [hi] at hs
    have he := eventProbability_compl_add (fun b => P.output b = true) (P.state 1 (thresholdAnswer i))
      (state_norm P 1 (thresholdAnswer i))
    have hfalse : (fun b => ¬P.output b = true) = (fun b => P.output b = false) := by
      funext b
      exact propext Bool.eq_false_iff.symm
    rw [hfalse] at he
    simp only [Bool.false_eq_true, ite_false]
    linarith only [he, hs]
  · simpa only [hi, ite_true] using hc i

end NPOracle
