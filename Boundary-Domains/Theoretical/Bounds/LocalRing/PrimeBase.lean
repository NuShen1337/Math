import Statement.Bounds.Congruence.LocalRing

/-! # Elementary arithmetic with a single allowed prime -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem local_int (p : ℕ) (a : ℤ) : localAt p a := by
  exact ⟨0,a,by simp⟩

theorem local_nat (p a : ℕ) : localAt p a := by
  simpa using local_int p (a : ℤ)

theorem local_zero (p : ℕ) : localAt p 0 := by
  simpa using local_int p 0

theorem local_one (p : ℕ) : localAt p 1 := by
  simpa using local_int p 1

theorem localAt.add (ha : localAt p a) (hb : localAt p b) : localAt p (a+b) := by
  obtain ⟨i,x,hx⟩ := ha
  obtain ⟨j,y,hy⟩ := hb
  refine ⟨i+j,x*(p:ℤ)^j+y*(p:ℤ)^i,?_⟩
  push_cast
  rw [← hx,← hy,pow_add]
  ring

theorem localAt.neg (ha : localAt p a) : localAt p (-a) := by
  obtain ⟨i,x,hx⟩ := ha
  exact ⟨i,-x,by rw [neg_mul,hx,Int.cast_neg]⟩

theorem localAt.sub (ha : localAt p a) (hb : localAt p b) : localAt p (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem localAt.mul (ha : localAt p a) (hb : localAt p b) : localAt p (a*b) := by
  obtain ⟨i,x,hx⟩ := ha
  obtain ⟨j,y,hy⟩ := hb
  exact ⟨i+j,x*y,by rw [Int.cast_mul,← hx,← hy,pow_add]; ring⟩

theorem local_sum {I : Type} [Fintype I] {f : I → ℝ} (hf : ∀ i, localAt p (f i)) :
    localAt p (∑ i, f i) := by
  suffices ∀ S : Finset I, localAt p (∑ i ∈ S, f i) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact local_zero p
  | @insert i s h ih => rw [sum_insert h]; exact (hf i).add ih

theorem multiple_zero (p m : ℕ) : multiple p m 0 := by
  exact ⟨0,local_zero p,by simp⟩

theorem multiple.local (h : multiple p m a) : localAt p a := by
  obtain ⟨z,hz,rfl⟩ := h
  exact (local_nat _ _).mul hz

theorem multiple.mul (ha : multiple p m a) (hb : localAt p b) : multiple p m (a*b) := by
  obtain ⟨z,hz,rfl⟩ := ha
  exact ⟨z*b,hz.mul hb,mul_assoc _ _ _⟩

theorem multiple.add (ha : multiple p m a) (hb : multiple p m b) : multiple p m (a+b) := by
  obtain ⟨z,hz,rfl⟩ := ha
  obtain ⟨w,hw,rfl⟩ := hb
  exact ⟨z+w,hz.add hw,(mul_add _ _ _).symm⟩

theorem multiple_sum {I : Type} [Fintype I] {f : I → ℝ} (hf : ∀ i, multiple p m (f i)) :
    multiple p m (∑ i, f i) := by
  suffices ∀ S : Finset I, multiple p m (∑ i ∈ S, f i) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact multiple_zero p m
  | @insert i s h ih => rw [sum_insert h]; exact (hf i).add ih

end BoundaryDomains.Bounds.Congruence
