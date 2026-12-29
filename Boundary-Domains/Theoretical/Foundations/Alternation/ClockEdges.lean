import Theoretical.Foundations.Alternation.ClockOrder

/-! # Compatibility is decided by the test bits after a clock increase -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

theorem test_history (x y : Word (Slot n)) (i : Fin n) :
    History (rules n) x y (test i) ↔ x (mark i) = y (mark i) := by
  constructor
  · intro h
    exact le_antisymm (h.1 _ ⟨i,rfl,rfl⟩) (h.2 _ (.inr (.inr ⟨i,rfl,rfl⟩)))
  intro h
  constructor
  · rintro _ ⟨j,rfl,e⟩
    have he : i = j := by simpa [test] using e
    exact he ▸ h.le
  · rintro _ (⟨j,k,rfl,e,_⟩|⟨j,k,rfl,e⟩|⟨j,rfl,e⟩)
    · simp [test,tick] at e
    · simp [test,mark] at e
    · have he : i = j := by simpa [test] using e
      exact he ▸ h.ge

theorem record_comparison {a b : ℕ} {m₁ m₂ b₁ b₂ : Fin n → Bool} (hab : a < b) (hb : b ≤ 2*n) :
    Compatible (rules n) (record a m₁ b₁) (record b m₂ b₂) ↔
      ∀ i, b₁ i = true → m₁ i = m₂ i → b₂ i = true := by
  constructor
  · exact fun h i hs hm => h (test i) hs ((test_history _ _ _).mpr hm)
  intro h v hx hist
  obtain ⟨i,hj,ha,hb'⟩ := clock_step hab hb
  obtain ⟨v,rfl⟩ := toLex.surjective v
  cases v with
  | inl j =>
    change binary n a j = true at hx
    change binary n b j = true
    rcases lt_trichotomy j i with hl|rfl|hl
    · exact (hj j hl).symm.trans hx
    · exact hb'
    have hf : binary n b i ≤ binary n a i := hist.2 (tick i) (.inl ⟨i,j,rfl,rfl,hl⟩)
    exact ((Bool.lt_iff.mpr ⟨ha,hb'⟩).not_ge hf).elim
  | inr v =>
    obtain ⟨v,rfl⟩ := toLex.surjective v
    cases v with
    | inl j =>
      have hf : binary n b i ≤ binary n a i :=
        hist.2 (tick i) (.inr (.inl ⟨i,j,rfl,rfl⟩))
      exact ((Bool.lt_iff.mpr ⟨ha,hb'⟩).not_ge hf).elim
    | inr j => exact h j hx ((test_history _ _ j).mp hist)

theorem start_comparison (X : SimpleGraph (Fin n)) {i j : Fin n} (h : i < j) :
    Compatible (rules n) (start X i) (start X j) ↔ ¬ X.Adj i j := by
  unfold start
  rw [record_comparison (by omega) (by omega)]
  constructor
  · intro hc he
    have hm := hc i (by simp) (by simp [he.symm])
    simp [h.ne] at hm
  · intro he k hk
    have : k = i := by simpa using hk
    subst k
    simp [h.ne,show ¬ X.Adj j i from fun e => he e.symm]

theorem start_stop (X : SimpleGraph (Fin n)) {i j : Fin n} (h : i ≤ j) :
    Compatible (rules n) (start X i) (stop j) := by
  unfold start stop
  rw [record_comparison (by omega) (by omega)]
  intro k hk
  have : k = i := by simpa using hk
  subst k
  simp

theorem stop_start (X : SimpleGraph (Fin n)) {i j : Fin n} (h : i < j) :
    Compatible (rules n) (stop i) (start X j) := by
  unfold start stop
  rw [record_comparison (by omega) (by omega)]
  simp

theorem stop_stop {i j : Fin n} (h : i < j) :
    Compatible (rules n) (stop i) (stop j) := by
  unfold stop
  rw [record_comparison (by omega) (by omega)]
  simp

end BoundaryDomains.Flips
