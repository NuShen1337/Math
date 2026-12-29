import Theoretical.Bounds.RankPatterns.TupleReduction

/-! # Finite rank boxes and the attainable scalar totals -/

noncomputable section
namespace BoundaryDomains.Bounds.Patterns

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} {F : Coeff} {E : V → V → Prop}
  {d n : ℕ} {P Q : Table V d} {A : Square d} {z w : ℝ} {r s : V → ℕ}

theorem feasible_nonempty (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    (feasible F E d z).Nonempty :=
  ⟨fun _ => 0,_,fits_zero F E d hz,fun _ => Matrix.rank_zero⟩

variable [Fintype V]

theorem bounded_patterns {S : Set (V → ℕ)} (h : ∀ r ∈ S, ∀ i, r i ≤ d) :
    S.Finite ∧ S.ncard ≤ (d+1)^(Fintype.card V) := by
  let f : (V → Fin (d+1)) → V → ℕ := fun r i => r i
  have hb : S ⊆ Set.range f :=
    fun r hr => ⟨fun i => ⟨r i,Nat.lt_succ_of_le (h r hr i)⟩,rfl⟩
  have hf : Function.Injective f :=
    fun _ _ he => funext fun i => Fin.ext (congrFun he i)
  refine ⟨(Set.finite_range _).subset hb,(Set.ncard_le_ncard hb (Set.finite_range _)).trans ?_⟩
  simp [Set.ncard_range_of_injective hf,Nat.card_eq_fintype_card]

theorem finite_feasible (F : Coeff) (E : V → V → Prop) (d : ℕ) (z : ℝ) :
    (feasible F E d z).Finite :=
  (bounded_patterns (d := d) (S := feasible F E d z) fun _ hr => rank_box hr).1

theorem decrement (hr : r ∈ feasible F E d z) (ht : ∑ i, r i = n+1) :
    ∃ s ∈ feasible F E d z, ∑ i, s i = n := by
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, r i ≠ 0 by omega)
  let s (i : V) := r i - (if i = j then 1 else 0)
  have h (i : V) : s i + (if i = j then 1 else 0) = r i := by
    by_cases he : i = j
    · simp only [s,he,ite_true]
      omega
    · simp [s,he]
  have he := sum_congr (s₁ := univ) rfl (fun i _ => h i)
  rw [sum_add_distrib,ht] at he
  simp only [sum_ite_eq',mem_univ,ite_true] at he
  exact ⟨s,downward hr (fun _ => Nat.sub_le _ _),Nat.add_right_cancel he⟩

theorem below_total (hr : r ∈ feasible F E d z) (ht : n ≤ ∑ i, r i) :
    ∃ s ∈ feasible F E d z, ∑ i, s i = n := by
  refine Nat.decreasingInduction' (P := fun k => ∃ s ∈ feasible F E d z, ∑ i, s i = k)
    ?_ ht ⟨r,hr,rfl⟩
  rintro k _ _ ⟨s,hs,hk⟩
  exact decrement hs hk

end BoundaryDomains.Bounds.Patterns
