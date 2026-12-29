import Theoretical.Foundations.Denominators.GridChoice
import Statement.Foundations.Experiments.Resources

/-! # A single denominator for a family of rounded subspaces -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

theorem budget_mono_order (hd : 0 < d) (hη : 0 < η) (hm : d ≤ m) :
    budget n d η ≤ budget n m η := by
  have hs : grid d η ≤ grid m η := by
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num)) hη.le
  unfold budget
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hs) _).trans ?_
  have hp := grid_pos (hd.trans_le hm) hη
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hm)

variable [Fintype V]

theorem simultaneous_grid (hd : 0 < d) (hη : 0 < η) (ht : η ≤ 1)
    {T : Table V d} (hp : Fits .real E z T) :
    ∃ b ≤ budget (Fintype.card V) d η, ∃ Q : Table V d,
      Fits .rational E (z+η) Q ∧ Clears b Q ∧
      (∀ v, (Q v).rank = (T v).rank) ∧ (∀ v, ‖T v-Q v‖ ≤ η/8) := by
  choose Q b h using fun v => grid_projection hd hη ht (hp.proj v) (hp.coeff v)
  refine ⟨∏ v, b v,?_,Q,⟨fun v => (h v).1,fun v => (h v).2.1,?_⟩,
    ⟨prod_pos fun v _ => (h v).2.2.2.2.1,?_⟩,
    fun v => (h v).2.2.1,fun v => (h v).2.2.2.1⟩
  · have ht' (v : V) : b v ≤ (2*grid d η)^(2*d) := by
      have hv : (T v).rank ≤ d := (rank_le_card_height _).trans_eq (Fintype.card_fin _)
      have hg := grid_pos hd hη
      exact (h v).2.2.2.2.2.1.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hv))
    refine (prod_le_prod (fun v (_ : v ∈ (univ : Finset V)) => ht' v)).trans ?_
    rw [prod_const,card_univ,← pow_mul,show 2*d*Fintype.card V = 2*Fintype.card V*d by ring]
    exact le_rfl
  · intro u v he
    have hs := product_error (hp.proj u) (h v).1 (h u).2.2.2.1 (h v).2.2.2.1
    rw [norm_sub_rev] at hs
    linarith [norm_sub_norm_le (Q u*Q v) (T u*T v),hp.edge u v he]
  · intro v i j
    obtain ⟨a,ha⟩ := (h v).2.2.2.2.2.2 i j
    obtain ⟨k,hk⟩ := dvd_prod_of_mem b (mem_univ v)
    refine ⟨(k:ℤ)*a,?_⟩
    rw [hk]
    push_cast
    rw [← ha]
    ring

theorem grid_score {T Q : Table V d} (h : ∀ v, (Q v).rank = (T v).rank) :
    score Q = score T := by
  simp [score,totalRank,h]

end BoundaryDomains.GridCost
