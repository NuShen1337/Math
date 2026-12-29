import Statement.Bounds.Congruence.CircleData
import Theoretical.Bounds.Rotation.Mirror
import Mathlib.NumberTheory.SumFourSquares

/-! # Four integer coordinates suffice for every prime -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem integer_length (hp : p.Prime) :
    ∃ n : ℕ, suitable p n := by
  by_cases he : p = 2
  · subst p
    exact ⟨7,by norm_num,⟨3,2,by norm_num⟩,-3,by norm_num,by norm_num⟩
  have hp' := hp.one_lt
  have h : 1 + ((p-1:ℕ):ℝ) = p := by rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
  have h2 : ¬p ∣ 2 := fun h => he ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have hn : ¬ (p:ℤ) ∣ 4 := by
    have : ¬ p ∣ 2*2 := fun k => (hp.dvd_mul.mp k).elim h2 h2
    exact_mod_cast this
  refine ⟨p-1,by exact_mod_cast (show 0 < p-1 by omega),?_,4-2*(p:ℤ),?_,?_⟩
  · rw [h]
    exact ⟨1,2,by rw [pow_one,div_mul_cancel₀ _ (by positivity)]; norm_num⟩
  · intro hh
    exact hn ((dvd_sub_left (dvd_mul_left (p:ℤ) 2)).mp hh)
  rw [h]
  push_cast
  field_simp
  ring

theorem basis_local (p : ℕ) (i j : Fin s) : localAt p (basis i j) := by
  by_cases h : j = i
  · rw [basis,h,Pi.single_eq_same]
    exact local_one _
  rw [basis,Pi.single_eq_of_ne h]
  exact local_zero _

theorem four_places (hs : 5 ≤ s) (i : Fin s) :
    ∃ f : Fin 4 ↪ Fin s, ∀ a, f a ≠ i := by
  let U := univ.erase i
  have hc : Fintype.card (Fin 4) ≤ Fintype.card (↥U) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    have hh := card_erase_add_one (mem_univ i)
    rw [card_univ,Fintype.card_fin] at hh
    unfold U
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨⟨fun a => (f a).1,fun _ _ h => f.injective (Subtype.ext h)⟩,
    fun a => (mem_erase.mp (f a).property).1⟩

theorem integer_vector (hs : 5 ≤ s) (i : Fin s) (n p : ℕ) :
    ∃ w : Fin s → ℝ, w i = 0 ∧ w ⬝ᵥ w = (n:ℝ) ∧ ∀ j, localAt p (w j) := by
  obtain ⟨f,hf⟩ := four_places hs i
  obtain ⟨a,b,c,d,hn⟩ := Nat.sum_four_squares n
  let g : Fin 4 → ℕ := ![a,b,c,d]
  let w := ∑ r, (g r : ℝ) • basis (f r)
  have he (r : Fin 4) : w (f r) = g r := by
    unfold w
    rw [Finset.sum_apply,sum_eq_single_of_mem r (mem_univ _)]
    · simp [basis]
    intro u _ hu
    simp [basis,Pi.single_eq_of_ne (show f r ≠ f u from fun h => hu (f.injective h).symm)]
  refine ⟨w,?_,?_,?_⟩
  · unfold w
    rw [Finset.sum_apply]
    exact sum_eq_zero fun r _ => by simp [basis,Pi.single_eq_of_ne (hf r).symm]
  · have hw : w ⬝ᵥ w = ∑ r, (g r:ℝ)^2 := by
      conv_lhs => lhs; unfold w
      rw [sum_dotProduct]
      exact sum_congr rfl fun r _ => by rw [smul_dotProduct,basis_dot,he,smul_eq_mul,sq]
    rw [hw,Fin.sum_univ_four]
    change (a:ℝ)^2+b^2+c^2+d^2 = n
    exact_mod_cast hn
  intro j
  unfold w
  rw [Finset.sum_apply]
  exact local_sum fun r => (local_nat p _).mul (basis_local p _ _)

end BoundaryDomains.Bounds.Congruence
