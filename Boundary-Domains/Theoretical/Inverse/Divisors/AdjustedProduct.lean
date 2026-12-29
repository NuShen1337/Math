import Theoretical.Inverse.Grassmann.GrassBounds

/-! # Cancelling common factors before testing divisibility -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset
open scoped Classical

variable {p m n k q l r s a b i : ℕ}

theorem product_units {I : Type} (hl : l.Prime) (S : Finset I) (A B : I → ℕ)
    (h : ∀ i ∈ S, ∃ c x y : ℕ, 0 < c ∧ A i = c*x ∧ B i = c*y ∧ ¬ l ∣ x) :
    ∃ c x y : ℕ, 0 < c ∧ (∏ i ∈ S, A i) = c*x ∧ (∏ i ∈ S, B i) = c*y ∧ ¬ l ∣ x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,1,1,one_pos,by simp,by simp,hl.not_dvd_one⟩
  | @insert i S hi ih =>
    obtain ⟨c,x,y,hc,hx,hy,hu⟩ := h i (mem_insert_self ..)
    obtain ⟨d,v,w,hd,hv,hw,ht⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨c*d,x*v,y*w,Nat.mul_pos hc hd,?_,?_,?_⟩
    · rw [prod_insert hi,hx,hv,mul_mul_mul_comm]
    · rw [prod_insert hi,hy,hw,mul_mul_mul_comm]
    · exact fun he => (hl.dvd_mul.mp he).elim hu ht

theorem product_nondvd (hl : l.Prime)
    (h : ∀ i, i < k → ∃ c x y : ℕ, 0 < c ∧ q^(n-i)-1 = c*x ∧ q^(k-i)-1 = c*y ∧
      ¬ l ∣ x)
    (he : reduced q n k = b * reduced q k k) : ¬ l ∣ b := by
  obtain ⟨c,x,y,hc,hx,hy,hu⟩ := product_units hl (Finset.range k)
    (fun i => q^(n-i)-1) (fun i => q^(k-i)-1) (fun i hi => h i (mem_range.mp hi))
  unfold reduced at he
  rw [hx,hy,mul_left_comm b] at he
  have hh := Nat.eq_of_mul_eq_mul_left hc he
  exact fun hb => hu (hh.symm ▸ dvd_mul_of_dvd_left hb y)

end BoundaryDomains.Phase
