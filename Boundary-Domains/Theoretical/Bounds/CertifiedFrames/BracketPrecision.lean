import Theoretical.Bounds.CertifiedFrames.BracketBasis
import Theoretical.Bounds.CertifiedFrames.SampleBudget

/-! # The bisection schedule certifies each requested coordinate accuracy -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Isolator Polynomial Filter Topology

variable {A : Data} {x : ℝ}

theorem digit_approximation (ha : Oriented A x) : Approximates (digits A) x := by
  intro n
  let m := refineBy (A.hi-A.lo) n
  let k := Nat.clog 2 (m+1)
  obtain ⟨_,_,hl,hr,hw⟩ := box_certified ha k
  let y := ((box A k).2:ℝ) - (box A k).1
  have hy : 0 ≤ y := sub_nonneg.mpr (hl.trans hr)
  have hpow : (m:ℝ)+1 ≤ 2^k := by
    have h : m+1 ≤ 2^k := Nat.le_pow_clog (by decide) _
    exact_mod_cast h
  have he : y*2^k = ((A.hi-A.lo:ℚ):ℝ) := by
    have he' := congrArg (fun v : ℚ => (v : ℝ)) hw
    simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_sub] at he'
    rw [Rat.cast_sub]
    exact he'
  have h₀ : y ≤ ((A.hi-A.lo:ℚ):ℝ) * (tolerance m:ℝ) := by
    rw [tolerance_cast,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← he]
    exact mul_le_mul_of_nonneg_left hpow hy
  change |((box A k).1:ℝ)-x| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]
  exact (sub_le_sub hr le_rfl).trans (h₀.trans (refine_bound _ _))

end BoundaryDomains.Bounds.FrameCode
