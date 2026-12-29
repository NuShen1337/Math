import Theoretical.Inverse.RateLaw.FastBarrier
import Theoretical.Inverse.RateLaw.FirstSignal

/-! # Necessary errors for either choice of map -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem path_error (u : Bool) (hh : 0 < h) (hp : 0 < p) (hd : 0 < d)
    (ht : 0 ≤ t) (he : price F (list u h p) d t = 0) :
    let l := Nat.log (radix h) d
    (if u then (1/2:ℝ)^(3*(radix p)^l) else 1/(radix p:ℝ)^l) ≤ 4*error h t := by
  obtain ⟨h₀,h₁⟩ := ratio_range u hp
  have h₂ : (ratio u p:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h₁
  obtain ⟨y,hy⟩ := price_steps hh (degree_pos u hp) (by positivity) h₂ hd ht he
  cases u
  · simpa [ratio,div_pow] using hy.linear (by positivity) h₂
  · have hs : Steps (Nat.log (radix h) d) (radix p) (1/2) (error h t) y := by
      simpa [ratio,degree] using hy
    refine (hs.fast (radix_large hp)).trans ?_
    have ha : 0 ≤ error h t := by unfold error; positivity
    linarith

theorem positive_price (u : Bool) (F : Coeff) (hh : 0 < h) (hp : 0 < p)
    (hd : 0 < d) : 0 < price F (list u h p) d 0 := by
  refine (price_nonneg _ _ _ _).lt_of_ne (fun he => ?_)
  have hs := path_error u hh hp hd le_rfl he.symm
  have hm := zero_lt_one.trans (radix_large hp)
  simp only [error,mul_zero] at hs
  split at hs <;> exact (not_lt.mpr hs) (by positivity)

end BoundaryDomains.Rates
