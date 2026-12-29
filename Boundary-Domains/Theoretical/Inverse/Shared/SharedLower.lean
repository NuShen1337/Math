import Theoretical.Inverse.Shared.SharedTrace
import Theoretical.Inverse.Shared.Isolator

/-! # The infimum and an arithmetic grid for the common price -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

theorem shared_le_price (F : Coeff) (a : IntervalTest) (ha : Isolates a x)
    (hd : 0 < d) : x ≤ price F (shared a) d 0 := by
  obtain ⟨X,hX,hp⟩ := price_attained F (shared a) d 0
  rw [← hp,le_div_iff₀ (by positivity : (0:ℝ) < d)]
  exact shared_lower a ha hX

theorem grid_above (hx : 2 ≤ x) (hn : 0 < n) :
    ∃ q : ℚ, x ≤ q ∧ (q:ℝ) ≤ x+1/n ∧ ∃ k : ℤ, n*(q-2) = k := by
  have hn' : (0:ℝ) < n := by positivity
  let k := ⌈(x-2)*n⌉₊
  have h₁ : (x-2)*n ≤ k := Nat.le_ceil _
  have h₂ : (k:ℝ) < (x-2)*n + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hx) hn'.le)
  refine ⟨2 + k/(n:ℚ),?_,?_,(k:ℤ),?_⟩
  · push_cast
    linarith [(le_div_iff₀ hn').mpr h₁]
  · push_cast
    have h : (k:ℝ) / n < x-2+1/n := by
      rw [div_lt_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
      exact h₂
    linarith
  · push_cast
    field_simp
    ring

theorem best_of_rate [Fintype J] {L : J → Expr V} {k : ℕ} (hk : 0 < k)
    (hl : ∀ d, 0 < d → x ≤ price F L d 0)
    (hu : ∀ᶠ n : ℕ in atTop, price F L (k*n) 0 ≤ x + 1/n) :
    best F L 0 = x := by
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine le_antisymm ?_ (le_best hl)
  have hs : Tendsto (fun n : ℕ => x + 1/n) atTop (𝓝 x) := by
    simpa using ht.const_add x
  refine ge_of_tendsto hs ?_
  filter_upwards [hu,eventually_gt_atTop 0] with n hn h
  exact (best_le _ _ _ (Nat.mul_pos hk h)).trans hn

end BoundaryDomains.Program
