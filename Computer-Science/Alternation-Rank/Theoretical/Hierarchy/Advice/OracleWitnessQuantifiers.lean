import Paper.Transcript
import Mathlib.Tactic.Push

namespace NPOracle

/-- On a fixed input and random tape, either output of an adaptive witness
oracle computation has the existential-universal transcript form. -/
theorem oracle_output_exists_forall {n : Nat} {W : Fin n → Type} [∀ i, Nonempty (W i)]
    (check : (i : Fin n) → History i → W i → Prop) (g : Transcript n → Bool) (bit : Bool) :
    g (run (fun i p => ∃ w, check i p w)) = bit ↔
      ∃ x : Transcript n, ∃ yes : ∀ i, W i, g x = bit ∧
        (∀ i, x i = true → check i (history x i) (yes i)) ∧
        ∀ i w, check i (history x i) w → x i = true := by
  classical
  let F : System n := fun i p => ∃ w, check i p w
  have hrun := run_spec F
  constructor
  · intro hout
    let yes (i : Fin n) : W i :=
      if hi : run F i = true then Classical.choose ((hrun i).mp hi) else Classical.choice inferInstance
    refine ⟨run F, yes, hout, ?_, fun i w hw => (hrun i).mpr ⟨w, hw⟩⟩
    intro i hi
    dsimp only [yes]
    rw [dite_eq_left hi]
    exact Classical.choose_spec ((hrun i).mp hi)
  · rintro ⟨x, yes, hout, hyes, hno⟩
    have hx : Runs F x := fun i => ⟨fun hi => ⟨yes i, hyes i hi⟩, fun ⟨w, hw⟩ => hno i w hw⟩
    exact runs_unique hrun hx ▸ hout

/-- The dual normal form uses a local witness to refute an asserted NO in
a well-certified transcript whose output is incorrect. -/
theorem oracle_output_forall_exists {n : Nat} {W : Fin n → Type} [∀ i, Nonempty (W i)]
    (check : (i : Fin n) → History i → W i → Prop) (g : Transcript n → Bool) (bit : Bool) :
    g (run (fun i p => ∃ w, check i p w)) = bit ↔
      ∀ x : Transcript n, ∀ yes : ∀ i, W i, ∃ refute : Option (Σ i, W i),
        g x = bit ∨ (¬ ∀ i, x i = true → check i (history x i) (yes i)) ∨
          match refute with
          | none => False
          | some ⟨i, w⟩ => x i = false ∧ check i (history x i) w := by
  classical
  constructor
  · intro h x yes
    by_cases hout : g x = bit
    · exact ⟨none, Or.inl hout⟩
    by_cases hyes : ∀ i, x i = true → check i (history x i) (yes i)
    · have hno : ¬ ∀ i w, check i (history x i) w → x i = true := by
        intro hnoAnswers
        apply hout
        let F : System n := fun i p => ∃ w, check i p w
        have hx : Runs F x := fun i =>
          ⟨fun hi => ⟨yes i, hyes i hi⟩, fun ⟨w, hw⟩ => hnoAnswers i w hw⟩
        exact runs_unique (run_spec F) hx ▸ h
      push Not at hno
      obtain ⟨i, w, hw, hi⟩ := hno
      exact ⟨some ⟨i, w⟩, Or.inr (Or.inr ⟨by simpa using hi, hw⟩)⟩
    · exact ⟨none, Or.inr (Or.inl hyes)⟩
  · intro h
    let F : System n := fun i p => ∃ w, check i p w
    have hr := run_spec F
    let yes (i : Fin n) : W i :=
      if hi : run F i = true then Classical.choose ((hr i).mp hi) else Classical.choice inferInstance
    obtain ⟨refute, hout | hyes | hrefute⟩ := h (run F) yes
    · exact hout
    · exfalso
      apply hyes
      intro i hi
      dsimp only [yes]
      rw [dite_eq_left hi]
      exact Classical.choose_spec ((hr i).mp hi)
    · cases refute with
      | none => exact hrefute.elim
      | some claim =>
        have h := (hr claim.1).mpr ⟨claim.2, hrefute.2⟩
        exact (Bool.false_ne_true (hrefute.1.symm.trans h)).elim

/-- A translate cover of oracle acceptance tapes has an
existential-universal-existential witness form. -/
theorem oracle_shift_cover_quantifiers {R : Type} {n : Nat} {W : Fin n → Type}
    [∀ i, Nonempty (W i)] (shift : R → R → R)
    (check : R → (i : Fin n) → History i → W i → Prop) (g : R → Transcript n → Bool) (t : Nat) :
    (∃ shifts : Fin t → R, ∀ r, ∃ j, g (shift r (shifts j))
      (run (fun i p => ∃ w, check (shift r (shifts j)) i p w)) = true) ↔
      ∃ shifts : Fin t → R, ∀ r (x : Fin t → Transcript n) (yes : Fin t → ∀ i, W i),
        ∃ j : Fin t, ∃ refute : Option (Σ i, W i),
          g (shift r (shifts j)) (x j) = true ∨
          (¬ ∀ i, x j i = true → check (shift r (shifts j)) i (history (x j) i) (yes j i)) ∨
          match refute with
          | none => False
          | some ⟨i, w⟩ => x j i = false ∧ check (shift r (shifts j)) i (history (x j) i) w := by
  classical
  constructor
  · rintro ⟨shifts, cover⟩
    refine ⟨shifts, fun r x yes => ?_⟩
    obtain ⟨j, h⟩ := cover r
    exact ⟨j, (oracle_output_forall_exists (check (shift r (shifts j)))
      (g (shift r (shifts j))) true).mp h (x j) (yes j)⟩
  · rintro ⟨shifts, cover⟩
    refine ⟨shifts, fun r => ?_⟩
    apply Classical.byContradiction
    intro h
    have counterexample (j : Fin t) :=
      mt (oracle_output_forall_exists (check (shift r (shifts j))) (g (shift r (shifts j))) true).mpr
        (not_exists.mp h j)
    simp only [not_forall, not_exists] at counterexample
    let x (j : Fin t) := (counterexample j).choose
    let yes (j : Fin t) := (counterexample j).choose_spec.choose
    obtain ⟨j, refute, hcert⟩ := cover r x yes
    apply (counterexample j).choose_spec.choose_spec refute
    simpa only [not_forall, not_exists] using hcert

end NPOracle
