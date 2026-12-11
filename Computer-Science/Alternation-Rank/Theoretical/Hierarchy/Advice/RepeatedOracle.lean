import Theoretical.Hierarchy.Advice.RepeatedOracleModel
import Theoretical.Hierarchy.Advice.OracleAmplification
import Theoretical.Hierarchy.Advice.OracleWitnessQuantifiers
import Paper.Transcript

open scoped BigOperators

namespace NPOracle

/-- Concatenating transcripts is faithful even though the repetitions are
allowed to consult an adaptive oracle on each block. -/
theorem repeated_run {copies n : Nat} (F : Fin copies → System n) (copy : Fin copies) :
    repeatedTranscript (run (repeatedSystem F)) copy = run (F copy) := by
  apply runs_unique _ (run_spec (F copy))
  intro i
  let x := run (repeatedSystem F)
  have hvalue (idx : Fin (copies * n)) (pair : Fin copies × Fin n) (hpair : finProdFinEquiv.symm idx = pair) :
      repeatedSystem F idx (history x idx) =
        F pair.1 pair.2 (history (repeatedTranscript x pair.1) pair.2) := by
    subst pair
    rfl
  have he := hvalue (repeatedIndex copy i) (copy, i) (finProdFinEquiv.symm_apply_apply (copy, i))
  exact he ▸ run_spec (repeatedSystem F) (repeatedIndex copy i)

/-- A single witness-oracle computation can carry out all repetitions in
consecutive blocks, using the same witness types in every block. -/
theorem repeated_oracle_majority {G : Type} [Fintype G] {n : Nat}
    {W : Fin n → Type} (check : G → (i : Fin n) → History i → W i → Prop)
    (out : G → Transcript n → Bool) (k : Nat) (tapes : Fin (2 * k) → G) :
    let checkBlock (i : Fin (2 * k * n)) (past : History i) (w : W (finProdFinEquiv.symm i).2) :=
      check (tapes (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 (repeatedHistory i past) w
    let tapeDecision (t : G) := out t (run (fun i p => ∃ w, check t i p w))
    tapes ∈ majorityAccept tapeDecision k ↔
      k < ∑ copy : Fin (2 * k), indicator (out (tapes copy)
        (repeatedTranscript (run (fun i p => ∃ w, checkBlock i p w)) copy) = true) 1 := by
  classical
  dsimp only
  simp only [majorityAccept, Finset.mem_filter, Finset.mem_univ, true_and, repetitionErrors]
  let F (copy : Fin (2 * k)) : System n := fun i p => ∃ w, check (tapes copy) i p w
  have h (copy : Fin (2 * k)) :
      repeatedTranscript (run (fun i p =>
        ∃ w : W (finProdFinEquiv.symm i).2,
          check (tapes (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 (repeatedHistory i p) w)) copy =
      run (F copy) := repeated_run F copy
  simp only [h, F]

/-- The amplified translate cover for a bounded-error adaptive oracle
computation has three alternating witness blocks. Repetitions use disjoint
transcript blocks, so the construction has exactly 2kn oracle answer slots. -/
theorem amplified_oracle_three_blocks_at {G : Type} [Group G] [Fintype G] {n : Nat}
    {W : Fin n → Type} [∀ i, Nonempty (W i)] (d k : Nat) (hsize : Fintype.card G ≤ 2 ^ d) (repetitions : 100 ≤ k) (width : d ≤ k) :
    ∀ (check : G → (i : Fin n) → History i → W i → Prop)
      (out : G → Transcript n → Bool) (answer : Bool),
      3 * eventCount G (fun tape => out tape (run (fun i p => ∃ w, check tape i p w)) ≠ answer) ≤
        Fintype.card G →
      let t := 2 * k * d + 1
      let R := Fin (2 * k) → G
      let V (i : Fin (2 * k * n)) := W (finProdFinEquiv.symm i).2
      let verify (tapes : R) (i : Fin (2 * k * n)) (past : History i) (w : V i) :=
        check (tapes (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 (repeatedHistory i past) w
      let report (tapes : R) (x : Transcript (2 * k * n)) : Bool :=
        decide (k < ∑ copy : Fin (2 * k), indicator (out (tapes copy)
          (repeatedTranscript x copy) = true) 1)
      (∃ shifts : Fin t → R, ∀ r (x : Fin t → Transcript (2 * k * n)) (yes : Fin t → ∀ i, V i),
        ∃ j : Fin t, ∃ refute : Option (Σ i, V i),
          report (r * shifts j) (x j) = true ∨
          (¬ ∀ i, x j i = true → verify (r * shifts j) i (history (x j) i) (yes j i)) ∨
          match refute with
          | none => False
          | some ⟨i, w⟩ => x j i = false ∧ verify (r * shifts j) i (history (x j) i) w) ↔ answer = true := by
  classical
  intro check out answer herr
  dsimp only
  let t := 2 * k * d + 1
  let R := Fin (2 * k) → G
  let V (i : Fin (2 * k * n)) := W (finProdFinEquiv.symm i).2
  let _ (i : Fin (2 * k * n)) : Nonempty (V i) := inferInstanceAs (Nonempty (W (finProdFinEquiv.symm i).2))
  let verify (tapes : R) (i : Fin (2 * k * n)) (past : History i) (w : V i) :=
    check (tapes (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 (repeatedHistory i past) w
  let report (tapes : R) (x : Transcript (2 * k * n)) : Bool :=
    decide (k < ∑ copy : Fin (2 * k), indicator (out (tapes copy) (repeatedTranscript x copy) = true) 1)
  let f (tape : G) := out tape (run (fun i p => ∃ w, check tape i p w))
  have hall (tapes : R) : report tapes (run (fun i past => ∃ w, verify tapes i past w)) = true ↔
      tapes ∈ majorityAccept f k := by
    simpa only [f, report, verify, V, decide_eq_true_eq] using
      (repeated_oracle_majority check out k tapes).symm
  have hcover :
      (∃ shifts : Fin t → R, ∀ r, ∃ j, report (r * shifts j)
        (run (fun i past => ∃ w, verify (r * shifts j) i past w)) = true) ↔ answer = true := by
    simpa only [CoversByShifts, hall] using majority_shift_cover_at d k hsize repetitions width f answer herr
  have hnormal := (oracle_shift_cover_quantifiers (W := V) (· * ·) verify report t).symm.trans hcover
  constructor
  · rintro ⟨shifts, h⟩
    apply hnormal.mp
    refine ⟨shifts, fun r x yes => ?_⟩
    obtain ⟨j, refute, hcert⟩ := h r x yes
    rcases refute with _ | ⟨i, w⟩
    · exact ⟨j, none, hcert⟩
    · exact ⟨j, some ⟨i, w⟩, hcert⟩
  · intro h
    obtain ⟨shifts, h⟩ := hnormal.mpr h
    refine ⟨shifts, fun r x yes => ?_⟩
    obtain ⟨j, refute, hcert⟩ := h r x yes
    rcases refute with _ | ⟨i, w⟩
    · exact ⟨j, none, hcert⟩
    · exact ⟨j, some ⟨i, w⟩, hcert⟩

theorem amplified_oracle_three_blocks {G : Type} [Group G] [Fintype G] {n : Nat}
    {W : Fin n → Type} [∀ i, Nonempty (W i)] (d : Nat) (hsize : Fintype.card G ≤ 2 ^ d) :
    ∃ k₀ : Nat, ∀ (check : G → (i : Fin n) → History i → W i → Prop)
      (out : G → Transcript n → Bool) (answer : Bool),
      3 * eventCount G (fun tape => out tape (run (fun i p => ∃ w, check tape i p w)) ≠ answer) ≤
        Fintype.card G →
      let k := max k₀ (d + 1)
      let t := 2 * k * d + 1
      let R := Fin (2 * k) → G
      let V (i : Fin (2 * k * n)) := W (finProdFinEquiv.symm i).2
      let verify (tapes : R) (i : Fin (2 * k * n)) (past : History i) (w : V i) :=
        check (tapes (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 (repeatedHistory i past) w
      let report (tapes : R) (x : Transcript (2 * k * n)) : Bool :=
        decide (k < ∑ copy : Fin (2 * k), indicator (out (tapes copy)
          (repeatedTranscript x copy) = true) 1)
      (∃ shifts : Fin t → R, ∀ r (x : Fin t → Transcript (2 * k * n)) (yes : Fin t → ∀ i, V i),
        ∃ j : Fin t, ∃ refute : Option (Σ i, V i),
          report (r * shifts j) (x j) = true ∨
          (¬ ∀ i, x j i = true → verify (r * shifts j) i (history (x j) i) (yes j i)) ∨
          match refute with
          | none => False
          | some ⟨i, w⟩ => x j i = false ∧ verify (r * shifts j) i (history (x j) i) w) ↔ answer = true := by
  refine ⟨100, amplified_oracle_three_blocks_at d (max 100 (d + 1)) hsize (Nat.le_max_left _ _) ?_⟩
  exact (Nat.le_succ d).trans (Nat.le_max_right _ _)

end NPOracle
