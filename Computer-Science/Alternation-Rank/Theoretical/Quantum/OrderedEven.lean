import Theoretical.Quantum.OrderedAdversaryModel
import Theoretical.Quantum.OrderedPhase

namespace NPOracle.OrderedAdversary

open scoped BigOperators

private def terminalCut (a : Nat) : ThresholdPhase (a + 1) :=
  ((Fin.last (a + 1)).castSucc, true)

/-- Keep a proper active threshold. The terminal threshold pads every other slot. -/
private def extendCut {a : Nat} (cut : ThresholdPhase a) : ThresholdPhase (a + 1) :=
  if cut.2 = true ∧ 0 < cut.1.val ∧ cut.1.val ≤ a then (cut.1.castSucc, true) else terminalCut a

private theorem terminal_retained {a : Nat} (i : Fin (a + 1)) :
    thresholdPhase (terminalCut a) i.castSucc = false := by
  have h : ¬a + 1 ≤ i.val := by omega
  simpa [thresholdPhase, terminalCut] using h

private theorem extend_cut_retained {a : Nat} (cut : ThresholdPhase a) (i : Fin (a + 1)) :
    thresholdPhase (extendCut cut) i.castSucc =
      Bool.xor (thresholdPhase cut 0) (thresholdPhase cut i) := by
  by_cases h : cut.2 = true ∧ 0 < cut.1.val ∧ cut.1.val ≤ a
  · have hzero : ¬cut.1.val ≤ 0 := by omega
    simp [extendCut, h, thresholdPhase, hzero]
  · rw [extendCut, ite_eq_right h, terminal_retained]
    by_cases ha : cut.2 = true
    · rcases Nat.eq_zero_or_pos cut.1.val with hz | hp
      · simp [thresholdPhase, ha, hz]
      · have hout : a < cut.1.val := Nat.lt_of_not_ge (fun hb => h ⟨ha, hp, hb⟩)
        have hi : ¬cut.1.val ≤ i.val := by omega
        have hzero : ¬cut.1.val ≤ 0 := by omega
        simp [thresholdPhase, ha, hi, hzero]
    · have hf : cut.2 = false := Bool.eq_false_iff.mpr ha
      simp [thresholdPhase, hf]

private theorem extend_cut_last {a : Nat} (cut : ThresholdPhase a) :
    thresholdPhase (extendCut cut) (Fin.last (a + 1)) = true := by
  unfold extendCut
  split
  · rename_i h
    have h' : cut.1.val ≤ a + 1 := by omega
    simp [thresholdPhase, h']
  · simp [thresholdPhase, terminalCut]

private theorem batch_word_append {a : Nat} (left right : List (ThresholdPhase a)) (i : Fin (a + 1)) :
    batchPhaseWord (left ++ right) i = Bool.xor (batchPhaseWord left i) (batchPhaseWord right i) := by
  induction left with
  | nil => simp [batchPhaseWord]
  | cons cut rest ih =>
    change Bool.xor (thresholdPhase cut i) (batchPhaseWord (rest ++ right) i) =
      Bool.xor (Bool.xor (thresholdPhase cut i) (batchPhaseWord rest i)) (batchPhaseWord right i)
    rw [ih, Bool.xor_assoc]

private theorem batch_word_constant {a : Nat} (cuts : List (ThresholdPhase a)) (i : Fin (a + 1))
    (v : Bool) (h : ∀ cut ∈ cuts, thresholdPhase cut i = v) :
    batchPhaseWord cuts i = (v && decide (cuts.length % 2 = 1)) := by
  induction cuts with
  | nil => cases v <;> rfl
  | cons cut rest ih =>
    change Bool.xor (thresholdPhase cut i) (batchPhaseWord rest i) =
      (v && decide ((rest.length + 1) % 2 = 1))
    rw [h cut List.mem_cons_self, ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    cases v
    · rfl
    · have he : (decide ((rest.length + 1) % 2 = 1) : Bool) = !(decide (rest.length % 2 = 1)) := by
        apply Bool.eq_iff_iff.mpr
        simp
        omega
      simp [he]

private def extendCuts {a : Nat} (m : Nat) (cuts : List (ThresholdPhase a)) :
    List (ThresholdPhase (a + 1)) :=
  cuts.map extendCut ++ List.replicate (m - cuts.length) (terminalCut a)

private theorem extend_cuts_length {a m : Nat} (cuts : List (ThresholdPhase a)) (hm : cuts.length ≤ m) :
    (extendCuts m cuts).length = m := by
  simp [extendCuts]
  omega

private theorem extend_cuts_retained {a : Nat} (m : Nat) (cuts : List (ThresholdPhase a)) (i : Fin (a + 1)) :
    batchPhaseWord (extendCuts m cuts) i.castSucc =
      Bool.xor (batchPhaseWord cuts 0) (batchPhaseWord cuts i) := by
  have hpad : batchPhaseWord (List.replicate (m - cuts.length) (terminalCut a)) i.castSucc = false := by
    rw [batch_word_constant _ _ false (fun c hc => by
      rw [(List.mem_replicate.mp hc).2]
      exact terminal_retained i)]
    rfl
  rw [extendCuts, batch_word_append, hpad, Bool.xor_false]
  clear hpad
  induction cuts with
  | nil => rfl
  | cons cut rest ih =>
    change Bool.xor (thresholdPhase (extendCut cut) i.castSucc) (batchPhaseWord (rest.map extendCut) i.castSucc) =
      Bool.xor (Bool.xor (thresholdPhase cut 0) (batchPhaseWord rest 0))
        (Bool.xor (thresholdPhase cut i) (batchPhaseWord rest i))
    rw [extend_cut_retained, ih]
    simp only [Bool.xor_assoc, Bool.xor_left_comm (thresholdPhase cut i) (batchPhaseWord rest 0)]

private theorem extend_cuts_last {a m : Nat} (cuts : List (ThresholdPhase a)) (hm : cuts.length ≤ m) :
    batchPhaseWord (extendCuts m cuts) (Fin.last (a + 1)) = decide (m % 2 = 1) := by
  rw [batch_word_constant _ _ true, extend_cuts_length cuts hm, Bool.true_and]
  intro cut hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨old, _, rfl⟩ := List.mem_map.mp hc
    exact extend_cut_last old
  · rw [(List.mem_replicate.mp hc).2]
    simp [terminalCut, thresholdPhase]

section States

variable {B : Type}

private theorem phase_composition (s t : B → Bool) (x : EuclideanSpace ℂ B) :
    phaseState s (phaseState t x) = phaseState (fun b => Bool.xor (s b) (t b)) x := by
  apply PiLp.ext
  intro b
  cases hs : s b <;> cases ht : t b <;> simp [phaseState, hs, ht]

private theorem phase_constant (flip : Bool) (x : EuclideanSpace ℂ B) :
    phaseState (fun _ => flip) x = if flip then -x else x := by
  cases flip <;> apply PiLp.ext <;> intro b <;> simp [phaseState]

variable [Fintype B]

private def phaseIsometry (s : B → Bool) : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B where
  toFun := phaseState s
  map_add' x y := by
    apply PiLp.ext
    intro b
    cases hs : s b <;> simp [phaseState, hs, add_comm]
  map_smul' c x := by
    apply PiLp.ext
    intro b
    cases hs : s b <;> simp [phaseState, hs]
  norm_map' x := phase_state_norm s x

variable {a : Nat} {width : Nat → Nat}

private noncomputable def extendPlan (P : PhasePlan B a width) : PhasePlan B (a + 1) width where
  initial := P.initial
  unit_initial := P.unit_initial
  cuts t b := extendCuts (width t) (P.cuts t b)
  bounded t b := (extend_cuts_length _ (P.bounded t b)).le
  post t := (P.post t).comp (phaseIsometry fun b => batchPhaseWord (P.cuts t b) 0)

private theorem extend_plan_retained (P : PhasePlan B a width) (t : Nat) (i : Fin (a + 1)) :
    (extendPlan P).state t i.castSucc = P.state t i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change P.post t (phaseState _ (phaseState _ ((extendPlan P).state t i.castSucc))) =
      P.post t (phaseState _ (P.state t i))
    rw [ih, phase_composition]
    congr 2
    funext b
    change Bool.xor (batchPhaseWord (P.cuts t b) 0)
      (batchPhaseWord (extendCuts (width t) (P.cuts t b)) i.castSucc) = _
    rw [extend_cuts_retained]
    cases batchPhaseWord (P.cuts t b) 0 <;> cases batchPhaseWord (P.cuts t b) i <;> rfl

private theorem extend_plan_last (P : PhasePlan B a width) (t : Nat) :
    (extendPlan P).state t (Fin.last (a + 1)) =
      if (∑ j ∈ Finset.range t, width j) % 2 = 1 then -((extendPlan P).state t 0) else (extendPlan P).state t 0 := by
  induction t with
  | zero => simp [PhasePlan.state, runPrefix]
  | succ t ih =>
    let Q := extendPlan P
    have hlast : Q.state (t + 1) (Fin.last (a + 1)) =
        Q.post t (if width t % 2 = 1 then -(Q.state t (Fin.last (a + 1))) else Q.state t (Fin.last (a + 1))) := by
      change Q.post t (phaseState (fun b => batchPhaseWord (extendCuts (width t) (P.cuts t b))
        (Fin.last (a + 1))) (Q.state t (Fin.last (a + 1)))) = _
      simp_rw [extend_cuts_last _ (P.bounded t _)]
      rw [phase_constant]
      simp
    have hfirst : Q.state (t + 1) 0 = Q.post t (Q.state t 0) := by
      change Q.post t (phaseState (fun b => batchPhaseWord (extendCuts (width t) (P.cuts t b))
        (0 : Fin (a + 1)).castSucc) _) = _
      simp_rw [extend_cuts_retained, Bool.xor_self]
      rw [phase_constant]
      rfl
    change Q.state (t + 1) (Fin.last (a + 1)) = _
    rw [hlast, hfirst, ih, Finset.sum_range_succ]
    by_cases h : width t % 2 = 1 <;> by_cases h' : (∑ j ∈ Finset.range t, width j) % 2 = 1
    · have hsum : ((∑ j ∈ Finset.range t, width j) + width t) % 2 ≠ 1 := by omega
      simp [h, h', hsum, Q]
    · have hsum : ((∑ j ∈ Finset.range t, width j) + width t) % 2 = 1 := by omega
      simp [h, h', hsum, Q]
    · have hsum : ((∑ j ∈ Finset.range t, width j) + width t) % 2 = 1 := by omega
      simp [h, h', hsum, Q]
    · have hsum : ((∑ j ∈ Finset.range t, width j) + width t) % 2 ≠ 1 := by omega
      simp [h, h', hsum, Q]

/-- Padding each batch to its scheduled width preserves every retained state.
At the new last rank the result differs from rank zero only by global sign. -/
theorem phase_plan_even_extension (P : PhasePlan B a width) :
    ∃ Q : PhasePlan B (a + 1) width,
      (∀ t i, Q.state t i.castSucc = P.state t i) ∧
      (∀ t, Q.state t (Fin.last (a + 1)) =
        if (∑ j ∈ Finset.range t, width j) % 2 = 1 then -(P.state t 0) else P.state t 0) := by
  refine ⟨extendPlan P, extend_plan_retained P, ?_⟩
  intro t
  have hzero := extend_plan_retained P t 0
  change (extendPlan P).state t 0 = P.state t 0 at hzero
  rw [extend_plan_last, hzero]

private def restrictCut (cut : ThresholdPhase (a + 1)) : ThresholdPhase a :=
  (⟨min cut.1.val (a + 1), lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩, cut.2)

private theorem restrict_word (cuts : List (ThresholdPhase (a + 1))) (i : Fin (a + 1)) :
    batchPhaseWord (cuts.map restrictCut) i = batchPhaseWord cuts i.castSucc := by
  induction cuts with
  | nil => rfl
  | cons cut rest ih =>
    change Bool.xor (thresholdPhase (restrictCut cut) i) (batchPhaseWord (rest.map restrictCut) i) =
      Bool.xor (thresholdPhase cut i.castSucc) (batchPhaseWord rest i.castSucc)
    rw [ih]
    have h : min cut.1.val (a + 1) ≤ i.val ↔ cut.1.val ≤ i.val := by
      simp [min_le_iff, not_le.mpr i.isLt]
    simp [thresholdPhase, restrictCut, h]

private noncomputable def restrictPlan (Q : PhasePlan B (a + 1) width) : PhasePlan B a width where
  initial := Q.initial
  unit_initial := Q.unit_initial
  cuts t b := (Q.cuts t b).map restrictCut
  bounded t b := by simpa only [List.length_map] using Q.bounded t b
  post := Q.post

private theorem restrict_plan_state (Q : PhasePlan B (a + 1) width) (t : Nat) (i : Fin (a + 1)) :
    (restrictPlan Q).state t i = Q.state t i.castSucc := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Q.post t (phaseState (fun b => batchPhaseWord ((Q.cuts t b).map restrictCut) i)
      ((restrictPlan Q).state t i)) = Q.post t (phaseState (fun b => batchPhaseWord (Q.cuts t b) i.castSucc)
        (Q.state t i.castSucc))
    simp_rw [ih, restrict_word]

/-- For an even number of retained ranks, adding one more rank of the first
parity preserves the attainable worst-case success at every fixed schedule. -/
theorem phase_plan_even_success_iff (hodd : a % 2 = 1) (rounds : Nat) (out : B → Bool) (p : ℝ) :
    (∃ P : PhasePlan B a width, ∀ i,
      p ≤ eventProbability (fun b => out b = parityLabel i) (P.state rounds i)) ↔
    (∃ Q : PhasePlan B (a + 1) width, ∀ i,
      p ≤ eventProbability (fun b => out b = parityLabel i) (Q.state rounds i)) := by
  constructor
  · rintro ⟨P, hp⟩
    obtain ⟨Q, hret, hlast⟩ := phase_plan_even_extension P
    refine ⟨Q, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · have hparity : parityLabel (Fin.last (a + 1)) = parityLabel (0 : Fin (a + 1)) := by
        have h : (a + 1) % 2 = 0 := by omega
        simp [parityLabel, h]
      rw [hlast, hparity]
      split <;> simpa only [eventProbability, PiLp.neg_apply, norm_neg] using hp 0
    · rw [hret]
      exact hp j
  · rintro ⟨Q, hq⟩
    refine ⟨restrictPlan Q, fun i => ?_⟩
    rw [restrict_plan_state]
    exact hq i.castSucc

end States

end NPOracle.OrderedAdversary
