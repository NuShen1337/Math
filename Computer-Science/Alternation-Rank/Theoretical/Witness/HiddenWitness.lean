import Paper.Score

namespace NPOracle

theorem envelope_minorant {S : Type} {le : S → S → Prop} {Q : S → Prop}
    (hrefl : ∀ x, le x x) {F : S} (h : SuccessorEnvelope le Q F) : Q F :=
  h F (hrefl F)

theorem envelope_monotone {S : Type} {le : S → S → Prop} {Q : S → Prop}
    (htrans : ∀ {x y z}, le x y → le y z → le x z) {F H : S} (hle : le F H)
    (h : SuccessorEnvelope le Q F) : SuccessorEnvelope le Q H :=
  fun J hHJ => h J (htrans hle hHJ)

variable {labels marks : Nat} {S : Type}
variable {le : S → S → Prop} {active : S → Fin labels → Prop}
variable {z : Witnesses labels marks}
variable {branches : List (Address labels marks × Bool) → Prop}

/-- Every tested address retains its membership result if it avoids an inactive mark. -/
theorem tested_membership_stable {F H : S}
    (hm : ∀ e, active F e → active H e) {a : Address labels marks}
    (havoid : ¬ NewlyMarked (active F) z a) :
    Marked (active F) z a ↔ Marked (active H) z a := by
  constructor
  · rintro ⟨ha, hz⟩
    exact ⟨hm _ ha, hz⟩
  · rintro ⟨_, hz⟩
    apply Classical.byContradiction
    intro hn
    apply havoid
    exact ⟨fun ha => hn ⟨ha, hz⟩, hz⟩

theorem branch_persists
    (hm : ∀ {F H}, le F H → ∀ e, active F e → active H e) {F : S}
    {br : List (Address labels marks × Bool)}
    (hbr : branches br) (haccept : AcceptsBranch (Marked (active F) z) br)
    (havoid : ∀ a ∈ br, ¬ NewlyMarked (active F) z a.1) :
    SuccessorEnvelope le (fun H => BranchQuery branches (Marked (active H) z)) F := by
  intro H hFH
  refine ⟨br, hbr, fun a ha => ?_⟩
  exact (tested_membership_stable (hm hFH) (havoid a ha)).symm.trans (haccept a ha)

theorem mismatch_hits_accepting_branch
    (hm : ∀ {F H}, le F H → ∀ e, active F e → active H e) {F : S}
    {br : List (Address labels marks × Bool)}
    (hbr : branches br) (haccept : AcceptsBranch (Marked (active F) z) br)
    (hmiss : ¬ SuccessorEnvelope le (fun H => BranchQuery branches (Marked (active H) z)) F) :
    ∃ a ∈ br, NewlyMarked (active F) z a.1 := by
  apply Classical.byContradiction
  intro hn
  exact hmiss (branch_persists (le := le) (active := active) hm hbr haccept
    fun a ha h => hn ⟨a, ha, h⟩)

private theorem event_union_bound {ι : Type} {samples : Nat} (tests : List ι)
    (bad : Fin samples → ι → Prop) (cap : Nat)
    (hcap : ∀ a ∈ tests, total (fun z => indicator (bad z a) 1) ≤ cap) :
    total (fun z => indicator (∃ a ∈ tests, bad z a) 1) ≤ tests.length * cap := by
  induction tests with
  | nil => simp [indicator, total_zero]
  | cons a as ih =>
    have hp : ∀ z, indicator (∃ u ∈ a :: as, bad z u) 1 ≤
        indicator (bad z a) 1 + indicator (∃ u ∈ as, bad z u) 1 := by
      intro z
      by_cases hx : ∃ u ∈ a :: as, bad z u
      · rw [indicator_true hx]
        obtain ⟨u, hmem, hu⟩ := hx
        rcases List.mem_cons.mp hmem with rfl | hmem
        · rw [indicator_true hu]
          omega
        · have htail : ∃ u ∈ as, bad z u := ⟨u, hmem, hu⟩
          rw [indicator_true htail]
          omega
      · rw [indicator_false hx]
        exact Nat.zero_le _
    have h := total_le hp
    rw [total_add] at h
    have ha := hcap a (List.mem_cons_self)
    have hb := ih fun u hu => hcap u (List.mem_cons_of_mem a hu)
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- Counting version of conditional persistence on a uniform list of possible secrets.
The caller supplies the per-address collision count in that conditional sample space. -/
theorem mismatch_count_bound
    (hm : ∀ {F H}, le F H → ∀ e, active F e → active H e) {F : S}
    {br : List (Address labels marks × Bool)} {samples : Nat}
    (ensemble : Fin samples → Witnesses labels marks) (cap : Nat)
    (hbr : branches br)
    (haccept : ∀ j, AcceptsBranch (Marked (active F) (ensemble j)) br)
    (hcap : ∀ a ∈ br, total
      (fun j => indicator (NewlyMarked (active F) (ensemble j) a.1) 1) ≤ cap) :
    total (fun j => indicator (¬ SuccessorEnvelope le
      (fun H => BranchQuery branches (Marked (active H) (ensemble j))) F) 1) ≤ br.length * cap := by
  apply Nat.le_trans _ (event_union_bound br (fun j a => NewlyMarked (active F) (ensemble j) a.1)
    cap hcap)
  apply total_le
  intro j
  by_cases he : ¬ SuccessorEnvelope le
      (fun H => BranchQuery branches (Marked (active H) (ensemble j))) F
  · rw [indicator_true he, indicator_true
      (mismatch_hits_accepting_branch (le := le) (active := active) hm hbr (haccept j) he)]
    exact Nat.le_refl _
  · rw [indicator_false he]
    exact Nat.zero_le _

end NPOracle
