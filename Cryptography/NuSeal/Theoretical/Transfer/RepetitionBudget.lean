import MathlibImports

/-! # A fixed repetition budget for the exact factor-32 cover threshold

This is only the arithmetic consequence of the explicit Holenstein decay
formula. It does not claim that an arbitrary game satisfies that formula.
The chosen repetition count depends on fixed base-gap/alphabet constants,
not on the input instance, edge count, or unknown satisfying strategy.
-/
namespace NuSeal.Exploration.RepetitionBudget

noncomputable def decay (gap : ℝ) : ℝ := 1-gap^3/6000

theorem decay_nonneg (gap : ℝ) (hg : 0<gap) (hg1 : gap≤1) : 0≤decay gap := by
  have hp : gap^3≤1 := pow_le_one₀ hg.le hg1
  unfold decay
  linarith

theorem decay_lt_one (gap : ℝ) (hg : 0<gap) : decay gap<1 := by
  have hp : 0<gap^3 := pow_pos hg _
  unfold decay
  linarith

/-- One count works for all instances and all candidate strategies. -/
theorem exists_fixed_repetitions (gap : ℝ) (hg : 0<gap) (ell : Nat) (hell : 0<ell) :
    ∃ t : Nat, 0<t ∧ (decay gap)^(t/ell)<(1/32768 : ℝ) := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ)<1/32768)
    (decay_lt_one gap hg)
  have hkpos : 0<k := by
    by_contra hn
    have hz : k=0 := by omega
    simp [hz] at hk
    linarith
  refine ⟨ell*k,Nat.mul_pos hell hkpos,?_⟩
  rwa [Nat.mul_div_cancel_left k hell]

theorem strict_count_of_probability_bound (E accepted : Nat) (hE : 0<E)
    (bound : ℝ) (hb : bound<(1/32768 : ℝ))
    (haccept : (accepted : ℝ)/(E : ℝ)≤bound) : 32768*accepted<E := by
  have hep : (0 : ℝ)<E := by exact_mod_cast hE
  have hp := (div_lt_iff₀ hep).mp (haccept.trans_lt hb)
  have hh : (32768 : ℝ)*accepted<E := by linarith
  exact_mod_cast hh

/-- The explicit game's acceptance estimate is the only input to this
arithmetic adapter. No new hardness or source-promise hypothesis is used. -/
theorem fixed_budget_strict_cover_threshold (gap : ℝ) (hg : 0<gap)
    (ell : Nat) (hell : 0<ell) :
    ∃ t : Nat, 0<t ∧ ∀ E accepted : Nat, 0<E →
      (accepted : ℝ)/(E : ℝ)≤(decay gap)^(t/ell) → 32768*accepted<E := by
  obtain ⟨t,ht,hbound⟩ := exists_fixed_repetitions gap hg ell hell
  refine ⟨t,ht,fun E accepted hE h => ?_⟩
  exact strict_count_of_probability_bound E accepted hE _ hbound h

end NuSeal.Exploration.RepetitionBudget

#print axioms NuSeal.Exploration.RepetitionBudget.fixed_budget_strict_cover_threshold
