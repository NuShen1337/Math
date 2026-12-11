import Theoretical.Semantic.ConflictSearchModel
import Theoretical.Semantic.Completion
import Mathlib.Data.Nat.Find

namespace NPOracle

namespace ConflictSearch

variable {D : Type} [DecidableEq D]

omit [DecidableEq D] in
private theorem minimum_exists {known : Finset (Finset D)} {a : Finset D} (ha : Hits a known) :
    ∃ chosen, Minimum known chosen := by
  classical
  let P (k : Nat) := ∃ c, Hits c known ∧ c.card = k
  have hex : ∃ k, P k := ⟨a.card, a, ha, rfl⟩
  obtain ⟨chosen, hchosen, hcard⟩ := Nat.find_spec hex
  exact ⟨chosen, hchosen, fun c hc => hcard.symm ▸ Nat.find_min' hex ⟨c, hc, rfl⟩⟩

theorem refinement_sound {all known : Finset (Finset D)} {a : Finset D} {steps : Nat}
    (h : Refines all known a steps) (hsub : known ⊆ all) :
    Minimum all a ∧ steps ≤ all.card - known.card := by
  induction h with
  | done hmin hfull =>
    exact ⟨⟨hfull, fun t ht => hmin.2 t (fun c hc => ht c (hsub hc))⟩, Nat.zero_le _⟩
  | @next known trial c chosen steps hmin hmem hbad trace ih =>
    have hnew : c ∉ known := fun hc => hbad (hmin.1 c hc)
    have hsub' : insert c known ⊆ all := Finset.insert_subset hmem hsub
    obtain ⟨hvalid, hb⟩ := ih hsub'
    have hc := Finset.card_le_card hsub'
    rw [Finset.card_insert_of_notMem hnew] at hb hc
    exact ⟨hvalid, by omega⟩

theorem refinement_exists (all known : Finset (Finset D)) (hsub : known ⊆ all)
    (a : Finset D) (ha : Hits a all) :
    ∃ chosen steps, Refines all known chosen steps := by
  classical
  obtain ⟨trial, ht⟩ := minimum_exists (fun c hc => ha c (hsub hc))
  by_cases hf : Hits trial all
  · exact ⟨trial, 0, Refines.done ht hf⟩
  · have hcounter : ∃ c ∈ all, ¬ ∃ p ∈ c, p ∈ trial := by
      apply Classical.byContradiction
      intro hn
      apply hf
      intro c hc
      exact Classical.byContradiction (fun hmiss => hn ⟨c, hc, hmiss⟩)
    obtain ⟨c, hmem, hbad⟩ := hcounter
    have hnew : c ∉ known := fun hc => hbad (ht.1 c hc)
    have hsub' : insert c known ⊆ all := Finset.insert_subset hmem hsub
    have hcard := Finset.card_le_card hsub'
    rw [Finset.card_insert_of_notMem hnew] at hcard
    obtain ⟨best, steps, hr⟩ := refinement_exists all (insert c known) hsub' a ha
    exact ⟨best, steps + 1, Refines.next ht hmem hbad hr⟩
termination_by all.card - known.card
decreasing_by
  have hstep : known.card < (insert c known).card := by
    rw [Finset.card_insert_of_notMem hnew]
    exact Nat.lt_succ_self _
  omega

end ConflictSearch

namespace SemanticConflict

variable {n : Nat}

private theorem hit_clause_iff (chosen : Finset (Label n)) (i : Fin n) (p q : History i) :
    (∃ sign ∈ clause i p q, sign ∈ chosen) ↔ BlocksComparison (selectedGraph chosen) i p q := by
  classical
  constructor
  · rintro ⟨sign, hmem, hsign⟩
    unfold clause at hmem
    obtain ⟨j, _, hm⟩ := Finset.mem_biUnion.mp hmem
    by_cases he : p j = q j
    · simp [he] at hm
    · rw [ite_eq_right he] at hm
      have hs := Finset.mem_singleton.mp hm
      subst sign
      cases hp : p j <;> cases hq : q j
      · exact (he (hp.trans hq.symm)).elim
      · exact ⟨j, Or.inr ⟨by simpa [hp, selectedGraph] using hsign, hp, hq⟩⟩
      · exact ⟨j, Or.inl ⟨by simpa [hp, selectedGraph] using hsign, hp, hq⟩⟩
      · exact (he (hp.trans hq.symm)).elim
  · rintro ⟨j, hj⟩
    have hs : (⟨i, (j, p j)⟩ : Label n) ∈ chosen ∧ p j ≠ q j := by
      rcases hj with ⟨hh, hp, hq⟩ | ⟨hh, hp, hq⟩
      · exact ⟨by simpa [hp, selectedGraph] using hh, fun he => Bool.noConfusion (hp.symm.trans (he.trans hq))⟩
      · exact ⟨by simpa [hp, selectedGraph] using hh, fun he => Bool.noConfusion (hp.symm.trans (he.trans hq))⟩
    refine ⟨_, ?_, hs.1⟩
    unfold clause
    apply Finset.mem_biUnion.mpr
    exact ⟨j, Finset.mem_univ _, by simp [hs.2]⟩

private theorem mem_constraints (F : System n) (c : Finset (Label n)) :
    c ∈ constraints F ↔
    ∃ (i : Fin n) (x y : Transcript n), CertifiedBefore F x i.val ∧ CertifiedBefore F y i.val ∧
      F i (history x i) ∧ ¬ F i (history y i) ∧ c = clause i (history x i) (history y i) := by
  classical
  simp [constraints]

theorem hits_iff_relative_valid (F : System n) (chosen : Finset (Label n)) :
    ConflictSearch.Hits chosen (constraints F) ↔ RelativeValid (selectedGraph chosen) F := by
  rw [certificate_conflicts_iff]
  constructor
  · intro h i x y hx hy h₁ h₂
    exact (hit_clause_iff chosen _ _ _).mp (h _ ((mem_constraints F _).mpr ⟨i, x, y, hx, hy, h₁, h₂, rfl⟩))
  · intro h c hc
    obtain ⟨i, x, y, hx, hy, h₁, h₂, rfl⟩ := (mem_constraints F _).mp hc
    exact (hit_clause_iff chosen _ _ _).mpr (h i x y hx hy h₁ h₂)

theorem minimum_signed_conflict_search (F : System n) :
    ∃ chosen : Finset (Label n), ∃ steps : Nat,
      ConflictSearch.Refines (constraints F) ∅ chosen steps ∧
      steps ≤ (constraints F).card ∧ RelativeValid (selectedGraph chosen) F ∧
        ∀ other, RelativeValid (selectedGraph other) F → chosen.card ≤ other.card := by
  classical
  have htop : RelativeValid (selectedGraph (Finset.univ : Finset (Label n))) F := by
    intro i x y _ _ hle h
    have hxy : history x i = history y i := by
      funext j
      exact Bool.eq_iff_iff.mpr ⟨(hle j).1 (Finset.mem_univ _), (hle j).2 (Finset.mem_univ _)⟩
    exact hxy ▸ h
  have hall := (hits_iff_relative_valid F _).mpr htop
  obtain ⟨chosen, steps, trace⟩ :=
    ConflictSearch.refinement_exists (constraints F) ∅ (Finset.empty_subset _) Finset.univ hall
  obtain ⟨hmin, hsteps⟩ := ConflictSearch.refinement_sound trace (Finset.empty_subset _)
  exact ⟨chosen, steps, trace, by simpa using hsteps, (hits_iff_relative_valid F _).mp hmin.1,
    fun other ho => hmin.2 _ ((hits_iff_relative_valid F _).mpr ho)⟩

end SemanticConflict

end NPOracle
