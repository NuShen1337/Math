import Theoretical.Bounds.ShiftChains.ShiftFeasibility

/-! # All finite chains decrease in rank and a terminal chain exists -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Classical

variable {K : Type} [RCLike K] {d q : ℕ} {A B : selfAdjoint (Block K d d)}

theorem chain_length (P : ℕ → selfAdjoint (Block K d d)) (k : ℕ)
    (h : ∀ i < k, supportStep (P i) (P (i+1))) :
    k + (P k).val.rank ≤ (P 0).val.rank := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h₂ := (step_rank (h k (Nat.lt_succ_self _))).2
    omega

theorem no_infinite_shifts (P : ℕ → selfAdjoint (Block K d d)) :
    ¬ ∀ i, supportStep (P i) (P (i+1)) := by
  intro h
  have h₁ := chain_length P ((P 0).val.rank+1) fun i _ => h i
  omega

theorem terminal_chain (L : Block K d d →ₗ[ℝ] (Fin q → ℝ)) (ha : A.val.PosSemidef) :
    ∃ (k : ℕ) (P : ℕ → selfAdjoint (Block K d d)),
      P 0 = A ∧ (∀ i, (P i).val.PosSemidef ∧ L (P i).val = L A.val) ∧
      (∀ i < k, supportStep (P i) (P (i+1))) ∧
      (∀ i ≥ k, P i = P k) ∧
      ∀ B, supportStep (P k) B → L B.val ≠ L (P k).val := by
  induction A using (measure (fun X : selfAdjoint (Block K d d) => X.val.rank)).wf.induction with
  | h A ih =>
    by_cases h : ∃ B, supportStep A B ∧ L B.val = L A.val
    · obtain ⟨B,hb,he⟩ := h
      obtain ⟨hp,hr⟩ := step_rank hb
      obtain ⟨k,P,hP,hf,hs,hc,ht⟩ := ih B hr hp
      let Q : ℕ → selfAdjoint (Block K d d) := fun i => Nat.casesOn i A P
      refine ⟨k+1,Q,rfl,?_,?_,?_,ht⟩
      · rintro (_|i)
        · exact ⟨ha,rfl⟩
        · exact ⟨(hf i).1,(hf i).2.trans he⟩
      · rintro (_|i) hi
        · change supportStep A (P 0)
          rwa [hP]
        · exact hs i (Nat.lt_of_succ_lt_succ hi)
      · rintro (_|i) hi
        · omega
        · exact hc i (Nat.le_of_succ_le_succ hi)
    · exact ⟨0,fun _ => A,rfl,fun _ => ⟨ha,rfl⟩,
        fun _ hi => (Nat.not_lt_zero _ hi).elim,fun _ _ => rfl,
        fun B hs he => h ⟨B,hs,he⟩⟩

end BoundaryDomains.Bounds.Reduction
