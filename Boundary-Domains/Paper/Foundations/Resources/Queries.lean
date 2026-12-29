import Paper.Foundations.Resources.Experiment

/-! # Countable threshold formulas

These are equivalences of mathematical predicates. A complexity class
assignment additionally requires an encoding and a decision procedure.
-/

noncomputable section
namespace BoundaryDomains
variable {V : Type*} [Fintype V] {E : V → V → Prop} {τ δ z : ℝ} {F H : Coeff}

theorem dyadic_pos (j : ℕ) : 0 < dyadic j := by unfold dyadic; positivity

theorem dyadic_small {x : ℝ} (hx : 0 < x) : ∃ j : ℕ, dyadic j < x :=
  exists_pow_lt_of_lt_one hx (by norm_num : (1/2:ℝ) < 1)

theorem optimum_le_envelope (F : Coeff) (E : V → V → Prop) {d : ℕ}
    (hd : 0 < d) (hz : 0 ≤ z) : optimum F E d z ≤ envelope F E z := by
  obtain ⟨P,hp,he⟩ := optimum_attained F E d hz
  rw [← he]
  exact hp.le_envelope hd

theorem envelope_gt_iff (hz : 0 ≤ z) : τ < envelope F E z ↔
    ∃ d : ℕ, 0 < d ∧ τ < optimum F E d z := by
  constructor
  · intro h
    obtain ⟨_,⟨d,hd,P,hp,rfl⟩,ht⟩ := exists_lt_of_lt_csSup
      (spectrum_nonempty F E hz) h
    exact ⟨d,hd,ht.trans_le hp.le_optimum⟩
  · rintro ⟨d,hd,h⟩
    exact h.trans_le (optimum_le_envelope _ _ hd hz)

theorem envelope_ge_dyadic (hz : 0 ≤ z) : τ ≤ envelope F E z ↔
    ∀ j : ℕ, ∃ d : ℕ, 0 < d ∧ τ - dyadic j < optimum F E d z := by
  simp_rw [← envelope_gt_iff hz]
  constructor
  · exact fun h j => (sub_lt_self _ (dyadic_pos j)).trans_le h
  · intro h
    by_contra! hlt
    obtain ⟨j,hj⟩ := dyadic_small (sub_pos.mpr hlt)
    linarith [h j]

/-- A single precision controls both the edge and score tests. -/
theorem soft_ge_dyadic : τ ≤ soft F E ↔
    ∀ j : ℕ, ∃ d : ℕ, 0 < d ∧ τ - dyadic j < optimum F E d (dyadic j) := by
  constructor
  · intro h j
    exact (envelope_gt_iff (dyadic_pos j).le).mp
      ((sub_lt_self _ (dyadic_pos j)).trans_le (h.trans (soft_le_envelope _ _ (dyadic_pos j))))
  · intro h
    apply le_soft
    intro z hz
    by_contra! hlt
    obtain ⟨j,hj⟩ := dyadic_small (lt_min hz (sub_pos.mpr hlt))
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hj
    have ht := ((envelope_gt_iff (dyadic_pos j).le).mpr (h j)).trans_le
      (envelope_mono _ _ (dyadic_pos j).le h₁.le)
    linarith

theorem limit_gap_dyadic : δ ≤ soft F E - strict H E ↔
    ∀ d : ℕ, 0 < d → ∀ j : ℕ, ∃ m : ℕ, 0 < m ∧
      optimum H E d 0 + δ - dyadic j < optimum F E m (dyadic j) := by
  simp_rw [← soft_ge_dyadic]
  constructor
  · intro h d hd
    have hp : optimum H E d 0 ≤ strict H E := optimum_le_envelope _ _ hd le_rfl
    linarith
  · intro h
    rw [le_sub_comm]
    exact envelope_le le_rfl fun d hd _ hp => hp.le_optimum.trans (le_sub_iff_add_le.mpr (h d hd))

theorem arithmetic_gap_dyadic : δ ≤ strict F E - strict H E ↔
    ∀ d : ℕ, 0 < d → ∀ j : ℕ, ∃ m : ℕ, 0 < m ∧
      optimum H E d 0 + δ - dyadic j < optimum F E m 0 := by
  simp_rw [← envelope_ge_dyadic (le_refl (0:ℝ))]
  change _ ↔ ∀ d : ℕ, 0 < d → optimum H E d 0 + δ ≤ strict F E
  constructor
  · intro h d hd
    have hp : optimum H E d 0 ≤ strict H E := optimum_le_envelope _ _ hd le_rfl
    linarith
  · intro h
    rw [le_sub_comm]
    exact envelope_le le_rfl fun d hd _ hp => hp.le_optimum.trans (le_sub_iff_add_le.mpr (h d hd))

end BoundaryDomains
