import Statement.Foundations.DiagonalGame.EntangledSlots
import Theoretical.Foundations.Dedicated.ActiveTrace

/-! # The two-outcome measurements as full strategies with spare slots -/

noncomputable section
namespace BoundaryDomains.Diagonal

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Bounds
open scoped Matrix

variable {V : Type} [Fintype V] {a b k : ℕ} {P : Table V a}
variable {E : V → V → Prop}

omit [Fintype V] in
theorem select_projection (hp : ∀ v, IsProjection (P v))
    (x : V ⊕ Fin k) (i : Option V) : IsProjection (select P x i) := by
  rcases x with u|s <;> cases i
  · exact Residual.complement (hp u)
  · rw [select]
    split
    · exact hp u
    · exact ⟨by simp,by simp⟩
  · exact projection_one _
  · rw [select]
    exact ⟨by simp,by simp⟩

theorem select_total (P : Table V a) (x : V ⊕ Fin k) : ∑ i, select P x i = 1 := by
  rw [Fintype.sum_option]
  cases x <;> simp [select]

theorem selector_complete (hp : ∀ v, IsProjection (P v)) (x : V ⊕ Fin k) :
    (∑ i, (select P x i)ᴴ * select P x i = 1) ∧
    (∑ i, ((select P x i)ᵀ)ᴴ * (select P x i)ᵀ = 1) := by
  have h i := select_projection hp x i
  have t i := Saturation.transpose_projection (h i)
  simp only [(h _).hermitian,(h _).idem,(t _).hermitian,(t _).idem,
    ← transpose_sum,select_total,transpose_one,and_self]

omit [Fintype V] in
theorem selector_weight (u v i j : V) :
    weight 1 (select (k:=k) P (.inl u) (some i)) (select (k:=k) P (.inl v) (some j))ᵀ =
      if i = u then (if j = v then Dedicated.joint (P u) (P v) else 0) else 0 := by
  by_cases hi : i = u
  · by_cases hj : j = v
    · simp [select,hi,hj,weight,Dedicated.joint]
    · simp [select,hi,hj,weight,energy,pair]
  simp [select,hi,weight,energy,pair]

theorem vertex_success (E : V → V → Prop) (P : Table V a) (u v : V) :
    expected E 1 (select (k:=k) P) (fun x i => (select P x i)ᵀ) (.inl u) (.inl v) =
      1 - (if u = v then 1 else 0) + Dedicated.bonus (k:=k) E P (.inl u) (.inl v) := by
  by_cases h : u = v
  · subst v
    simp [expected,selector_weight,Dedicated.bonus]
  simp only [expected,Sum.inl.injEq,h,↓reduceIte,Dedicated.bonus,selector_weight]
  have he (i : V) : (∑ j, if i = j ∨ E i j ∨ E j i then
      if i = u then if j = v then Dedicated.joint (P u) (P v) else 0 else 0 else 0) =
      if i = u then if E u v ∨ E v u then Dedicated.joint (P u) (P v) else 0 else 0 := by
    by_cases hi : i = u
    · subst i
      rw [sum_eq_single v]
      · simp [h]
      · intro j _ hj
        simp [hj]
      · simp
    simp [hi]
  rw [sum_congr rfl (fun i _ => he i),sum_ite_eq',ite_eq_left (mem_univ u)]
  split <;> ring

theorem selector_average (E : V → V → Prop) (P : Table V a) (k : ℕ) :
    average E 1 (select (k:=k) P) (fun x i => (select P x i)ᵀ) =
      Dedicated.success E P k := by
  rw [average,Dedicated.success]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rcases x with u|s <;> rcases y with v|t
  · simpa only [Sum.inl.injEq] using vertex_success (k:=k) E P u v
  · simp [expected,select,weight,energy,pair,Dedicated.bonus]
  · simp [expected,select,weight,energy,pair,Dedicated.bonus]
  · by_cases h : s = t <;> simp [expected,select,weight,energy,pair,Dedicated.bonus,h]

end BoundaryDomains.Diagonal
