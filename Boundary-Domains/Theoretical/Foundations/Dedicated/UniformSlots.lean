import Theoretical.Foundations.Dedicated.ActiveTrace

/-! # Averaging the ordered question pairs including spare slots -/

noncomputable section
namespace BoundaryDomains.Dedicated

open Matrix Finset
open scoped Matrix Classical

variable {V : Type} [Fintype V] {d k : ℕ} {P : Table V d}
variable {E : V → V → Prop}

theorem total_bonus (ha : ∀ x y, E x y → ¬ E y x) (hp : ∀ v, IsProjection (P v)) :
    (∑ x : V ⊕ Fin k, ∑ y : V ⊕ Fin k, bonus E P x y) = score P - 2 * traceError E P := by
  have aux (u : V) :
      (∑ v : V ⊕ Fin k, bonus E P (.inl u) v) =
      ∑ v : V, bonus (k:=k) E P (.inl u) (.inl v) := by
    rw [Fintype.sum_sum_type]
    simp only [show ∀ i : Fin k, bonus E P (.inl u) (.inr i) = 0 from fun _ => rfl,
      sum_const_zero,add_zero]
  rw [Fintype.sum_sum_type]
  have hzero (i : Fin k) : (∑ y : V ⊕ Fin k, bonus E P (.inr i) y) = 0 := by
    apply sum_eq_zero
    rintro (v|v) _ <;> rfl
  simp only [aux,hzero,sum_const_zero,add_zero,bonus_pair ha hp,← sum_div,sum_sub_distrib]
  simp only [sum_ite_eq,mem_univ,↓reduceIte,score,totalRank,traceError,Nat.cast_sum]
  rw [sum_comm (f:=fun u v => if E u v then (P u * P v).trace.re else 0)]
  ring

theorem uniform_success (k : ℕ) (hn : 0 < Fintype.card V + k)
    (ha : ∀ x y, E x y → ¬ E y x) (hp : ∀ v, IsProjection (P v)) :
    let N : ℝ := Fintype.card V + k
    success E P k = 1 - 1/N + (score P - 2*traceError E P)/N^2 := by
  have hn' : 0 < (Fintype.card V:ℝ) + k := by exact_mod_cast hn
  simp only [success,sum_add_distrib,sum_sub_distrib,total_bonus ha hp,
    sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
  field_simp

end BoundaryDomains.Dedicated
