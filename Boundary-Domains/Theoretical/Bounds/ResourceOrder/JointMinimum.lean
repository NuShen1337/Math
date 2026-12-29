import Statement.Bounds.ResourceOrder.PairedCaps

/-! # Adjoint inequalities for positive joint caps -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {X : Type*} {A : Experiment X} {q : X → ℕ} {z t : ℝ} {d b i j : ℕ}

theorem meets.raise (h : A.meets q z t d b) (hi : d ≤ i) (hj : b ≤ j) :
    A.meets q z t i j := by
  obtain ⟨hd,hb,x,hx,hq,he,hs⟩ := h
  exact ⟨hd.trans_le hi,hb.trans_le hj,x,hx.trans (by exact_mod_cast hi),hq.trans hj,he,hs⟩

theorem denominator_le : A.denominator q z t d ≤ b ↔ A.meets q z t d b := by
  refine ⟨fun h => ?_,fun h => iInf_le_of_le b (iInf_le_of_le h le_rfl)⟩
  obtain ⟨j,hj⟩ := ENat.exists_eq_iInf
    (fun k : ℕ => ⨅ _ : A.meets q z t d k, (k : ℕ∞))
  unfold denominator at h
  rw [← hj] at h
  by_cases hx : A.meets q z t d j
  · have : (j : ℕ∞) ≤ b := by simpa [hx] using h
    exact hx.raise le_rfl (by exact_mod_cast this)
  · simp [hx] at h

theorem orderAt_le : A.orderAt q z t b ≤ d ↔ A.meets q z t d b := by
  refine ⟨fun h => ?_,fun h => iInf_le_of_le d (iInf_le_of_le h le_rfl)⟩
  obtain ⟨i,hi⟩ := ENat.exists_eq_iInf
    (fun k : ℕ => ⨅ _ : A.meets q z t k b, (k : ℕ∞))
  unfold orderAt at h
  rw [← hi] at h
  by_cases hx : A.meets q z t i b
  · have : (i : ℕ∞) ≤ d := by simpa [hx] using h
    exact hx.raise (by exact_mod_cast this) le_rfl
  · simp [hx] at h

theorem cap_antitone (A : Experiment X) (q : X → ℕ) (z t : ℝ) :
    Antitone (A.denominator q z t) ∧ Antitone (A.orderAt q z t) := by
  constructor
  · intro i j hij
    exact le_iInf fun b => le_iInf fun h => denominator_le.mpr (h.raise hij le_rfl)
  · intro i j hij
    exact le_iInf fun d => le_iInf fun h => orderAt_le.mpr (h.raise le_rfl hij)

end BoundaryDomains.Bounds.Experiment
