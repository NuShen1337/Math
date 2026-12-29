import Paper.Bounds.JointBudgets.GridSchedule

/-! # Following a moving complex witness through both integer caps -/

noncomputable section
namespace BoundaryDomains.Bounds.JointBudget

open Filter Topology GridCost Patterns
open scoped ENat Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
  {d n B M : ℕ} {η z τ : ℝ} {P : Table V d}

variable {D b : ℕ → ℕ} {u : ℕ → ℝ}

theorem soft_allowed (hw : Reaches .complex E (z/2) τ d) (hz : 0 < z) (ht : z ≤ 1)
    (hM : 2*d ≤ M) (hb : allowance (Fintype.card V) (2*d) (z/2) ≤ B) :
    τ ≤ budgetValue E M B z := by
  obtain ⟨hd,P,hP,hp⟩ := hw.realify
  rw [two_mul] at hM hb
  have ha := rounded_allowed hP hd le_rfl (half_pos hz) (by linarith) hb
  rw [add_halves] at ha
  exact hp.trans (ha.trans (budget_mono E (ENat.natCast_le_natCast.mpr hM) le_rfl le_rfl))

theorem any_upper (E : V → V → Prop) (M B : ℕ) (hz : 0 ≤ z) :
    budgetValue E M B z ≤ envelope .complex E z := by
  have hn := (score_nonneg _).trans ((fits_zero .complex E 1 hz).le_envelope Nat.one_pos)
  exact budget_le hn fun _ hd _ _ _ _ hp _ =>
    (hp.extend (H := .complex) (fun _ _ => by simp [Coeff.admits])).le_envelope hd

theorem soft_schedule (E : V → V → Prop) (hu : Tendsto u atTop (𝓝[>] 0))
    (hv : ∀ᶠ j in atTop, ∃ m, Reaches .complex E (u j/2) (soft .complex E - 1/(j:ℝ)) m ∧
      2*m ≤ D j ∧ allowance (Fintype.card V) (2*m) (u j/2) ≤ b j) :
    Tendsto (fun j => budgetValue E (D j) (b j) (u j)) atTop (𝓝 (soft .complex E)) := by
  have ht : Tendsto (fun j : ℕ => (1:ℝ)/(j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := ht.const_sub (soft .complex E)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
    ((envelope_tendsto .complex E).comp hu) ?_ ?_
  · filter_upwards [hv,hu.eventually self_mem_nhdsWithin,
      hu.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))] with j hj hz ht'
    obtain ⟨m,hw,hM,hb⟩ := hj
    exact soft_allowed hw hz (le_of_lt ht') hM hb
  · filter_upwards [hu.eventually self_mem_nhdsWithin] with j hz
    exact any_upper E (D j) (b j) (le_of_lt hz)

end BoundaryDomains.Bounds.JointBudget
