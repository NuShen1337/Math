import Theoretical.Inverse.AverageOrders.SkewColumns
import Theoretical.Inverse.AverageOrders.ScalarMean
import Theoretical.Foundations.Scales.ScaleParity

/-! # The scalar test bounds the whole-space multiplier in every field -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Matrix.Norms.L2Operator Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem repeat_scalar (a : ℂ) (k d : ℕ) :
    repeatMap k (a • (1 : Square d)) = a • (1 : Square (d*k)) := by
  rw [← repeat_one k d]
  ext i j
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [Matrix.smul_apply,repeat_entry,repeat_entry]
  split <;> simp

theorem scalar_obstruction (h : AverageOrder F k) :
    ∃ B : Square k, (∀ i j, F.admits (B i j)) ∧ Bᴴ = -B ∧
      Bᴴ*B = (63:ℂ) • (1 : Square k) := by
  have hf : F.admits (1/8:ℂ) := by simpa using F.rational_scalar (1/8)
  have hx : ∀ i j, F.admits (((1/8:ℂ) • (1 : Square 1)) i j) :=
    fun i j => Coeff.mul hf (Alignment.identity_field F i j)
  have hn : ‖(1/8:ℂ) • (1 : Square 1)‖ ≤ 1 := by rw [norm_smul];norm_num
  obtain ⟨U,V,hu,_,he⟩ := h 1 one_pos _ hx hn
  rw [repeat_scalar,smul_smul,show (2:ℂ)*(1/8) = 1/4 by norm_num] at he
  have hd := scalar_deviation hu he
  rwa [one_mul] at hd

theorem no_pair_63 (x y : ℚ) : x^2+y^2 ≠ 63 := by
  intro h
  exact no_sixty_three x y 0 (by rw [h];norm_num)

theorem scalar_minimum (hk : 0 < k) (h : AverageOrder F k) : multiplier F ≤ k := by
  obtain ⟨B,hf,hs,hg⟩ := scalar_obstruction h
  have hb : HasScale F 63 k := ⟨B,hf,by simpa using hg⟩
  cases F with
  | complex => exact hk
  | real =>
    by_contra! he
    rw [multiplier] at he
    obtain rfl : k = 1 := by omega
    exact skew_one hf hs hg
  | gaussian =>
    have hh := gaussian_even (by norm_num) no_pair_63 hb
    by_contra! he
    rw [multiplier] at he
    obtain rfl : k = 2 := by omega
    exact skew_two hf hs hg
  | rational =>
    have hh := rational_four (by norm_num) no_pair_63 hb
    by_contra! he
    rw [multiplier] at he
    obtain rfl : k = 4 := by omega
    exact skew_four hf hs hg

end BoundaryDomains.Factor
