import Theoretical.Inverse.RateLaw.PickLevel
import Paper.Inverse.RateClock.ClockPrice

/-! # Rounding the first depth satisfying the required accuracy -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem clock_ceiling (u : Bool) (hh : 0 < h) (hp : 0 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ F : Coeff,
      ∃ d : ℕ, 0 < d ∧ price F (list u h p) d t = 0 ∧
        (d:ℝ) ≤ A*size u (h/p:ℝ) t := by
  have hm := zero_lt_one.trans (radix_large hh)
  have hv := zero_lt_one.trans (radix_large hp)
  refine ⟨8*radix h * ((radix p:ℝ)*2)^((h:ℝ)/p),by positivity,?_⟩
  filter_upwards [Joint.positive,gauge_large u] with t ht hg F
  obtain ⟨n,hn,hl⟩ := pick_level (radix_large hp) (show 1 ≤ 2*gauge u t by linarith)
  have hs := signal_enough u hm hp ht hn
  obtain ⟨h₀,h₁⟩ := ratio_range u hp
  have hr := h₁.trans (by norm_num : (1:ℚ)/2 ≤ 1)
  have he := (ladder_price F hh (degree_pos u hp) h₀.le hr (n+1)).2
  refine ⟨8*(radix h)^(n+1),by positivity,le_antisymm
    ((price_antitone F _ _ (signal_range h₀.le hr _ _ _).1 hs).trans_eq he)
    (price_nonneg _ _ _ _),?_⟩
  rw [← mul_assoc] at hl
  have hc := Real.rpow_le_rpow (by positivity) hl (show 0 ≤ (h:ℝ)/p by positivity)
  rw [Real.mul_rpow (by positivity) (zero_le_one.trans hg),depth_power hp] at hc
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ',← mul_assoc,mul_assoc (8*_:ℝ)]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end BoundaryDomains.Rates
