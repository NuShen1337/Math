import Theoretical.Quantum.OrderedGramOptimum

open scoped BigOperators

namespace NPOracle.OrderedGramSDP

open OrderedAdversary

variable {a r : Nat} {p : ℝ} {left right : Nat → Nat}

theorem phase_achieves_schedule_mono (hwidth : ∀ t < r, left t ≤ right t)
    (h : PhaseAchieves a left r p) : PhaseAchieves a right r p := by
  classical
  obtain ⟨B, finite, P, out, hp⟩ := h
  let _ : Fintype B := finite
  let Q : PhasePlan B a right :=
    { initial := P.initial
      unit_initial := P.unit_initial
      cuts t b := if t < r then P.cuts t b else []
      bounded t b := by
        by_cases ht : t < r
        · simpa only [ite_eq_left ht] using (P.bounded t b).trans (hwidth t ht)
        · simp [ht]
      post := P.post }
  have he (i : Fin (a + 1)) (t : Nat) (ht : t ≤ r) : Q.state t i = P.state t i := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht' : t < r := ht
      have hcuts (b : B) : Q.cuts t b = P.cuts t b := by simp only [Q, ite_eq_left ht']
      change P.post t (phaseState (fun b => batchPhaseWord (Q.cuts t b) i) (Q.state t i)) =
        P.post t (phaseState (fun b => batchPhaseWord (P.cuts t b) i) (P.state t i))
      simp only [hcuts, ih ht'.le]
  exact ⟨B, finite, Q, out, fun i => he i r le_rfl ▸ hp i⟩

theorem gram_sdp_schedule_congr (hwidth : ∀ t < r, left t = right t) :
    Nonempty (FeasiblePoint a left r p) ↔ Nonempty (FeasiblePoint a right r p) := by
  rw [gram_sdp_iff_phase_achieves, gram_sdp_iff_phase_achieves]
  exact ⟨phase_achieves_schedule_mono (fun t ht => (hwidth t ht).le),
    phase_achieves_schedule_mono (fun t ht => (hwidth t ht).symm.le)⟩

/-- With a fixed number of batches and a total query budget, one of the finitely
many width schedules attains the best Gram SDP value. -/
theorem gram_sdp_best_schedule (a r budget : Nat) :
    ∃ (width : Nat → Nat) (best : ℝ), (∑ t : Fin r, width t) ≤ budget ∧
      Nonempty (FeasiblePoint a width r best) ∧ ∀ p,
        (∃ other : Nat → Nat, (∑ t : Fin r, other t) ≤ budget ∧
          Nonempty (FeasiblePoint a other r p)) ↔ p ≤ best := by
  classical
  let Schedule := {w : Fin r → Fin (budget + 1) // (∑ t : Fin r, (w t).val) ≤ budget}
  let _ : Fintype Schedule := Fintype.ofFinite Schedule
  let extend (s : Schedule) (t : Nat) := if h : t < r then (s.val ⟨t, h⟩).val else 0
  have hvalue (s : Schedule) (t : Fin r) : extend s t = (s.val t).val := by
    simp [extend, t.isLt]
  have hbudget (s : Schedule) : (∑ t : Fin r, extend s t) ≤ budget := by
    simpa only [hvalue] using s.property
  have hnonempty : Nonempty Schedule := ⟨⟨fun _ => 0, by simp⟩⟩
  let _ : Nonempty Schedule := hnonempty
  choose opt hopt using fun s : Schedule => gram_sdp_attains (a := a) (width := extend s) (r := r)
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ opt Finset.univ_nonempty
  refine ⟨extend s, opt s, hbudget s, (hopt s).1, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨other, hb, hp⟩
    have hcoord (t : Fin r) : other t ≤ budget :=
      (Finset.single_le_sum (f := fun j : Fin r => other j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hb
    let w : Schedule := ⟨fun t => ⟨other t, Nat.lt_succ_of_le (hcoord t)⟩, hb⟩
    have hsame (t : Nat) (ht : t < r) : other t = extend w t := by simp [extend, ht, w]
    have hfit := (gram_sdp_schedule_congr hsame).mp hp
    exact (((hopt w).2 p).mp hfit).trans (hs w (Finset.mem_univ w))
  · intro hp
    exact ⟨extend s, hbudget s, ((hopt s).2 p).mpr hp⟩

end NPOracle.OrderedGramSDP
