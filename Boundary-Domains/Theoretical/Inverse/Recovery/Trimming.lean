import Theoretical.Inverse.Axes.Retained
import Theoretical.Inverse.LocalEstimates.LocalPolar

/-! # Discarding the two low-rank errors on a common subspace -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

theorem trim_once {X D R : Square d} (hx : IsProjection X)
    (hr : ‖D * X - R‖ ≤ z) :
    ∃ H : Square d, IsProjection H ∧ X * H = H ∧ X.rank ≤ H.rank + R.rank ∧
      ‖D * H‖ ≤ z := by
  obtain ⟨H,hh,_,he,ht,hl⟩ := field_trim (A := R) (F := .complex) hx
    (fun _ _ => trivial) (fun _ _ => trivial)
  have hu := (norm_mul_le (D*X-R) H).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hh.norm_le_one).trans hr)
  rw [sub_mul,Matrix.mul_assoc D,he,ht,sub_zero] at hu
  exact ⟨H,hh,he,hl,hu⟩

theorem trim_both {X D E R S : Square d} (hx : IsProjection X)
    (hr : ‖D * X - R‖ ≤ z) (hs : ‖E * X - S‖ ≤ z) :
    ∃ H : Square d, IsProjection H ∧ X.rank ≤ H.rank + R.rank + S.rank ∧
      ‖D * H‖ ≤ z ∧ ‖E * H‖ ≤ z := by
  obtain ⟨G,hg,he,hl,hu⟩ := trim_once hx hr
  have hh := (norm_mul_le (E*X-S) G).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hg.norm_le_one).trans hs)
  rw [sub_mul,Matrix.mul_assoc E,he] at hh
  obtain ⟨H,hH,hk,hv,hw⟩ := trim_once hg hh
  have hq := (norm_mul_le (D*G) H).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hH.norm_le_one).trans hu)
  rw [Matrix.mul_assoc D,hk] at hq
  have ht := rank_mul_le_left S G
  exact ⟨H,hH,by omega,hq,hw⟩

theorem separated {X D E : Square d} (hx : IsProjection X)
    (hz : 0 ≤ z) (n : ℕ)
    (hd : Near (localAllowance .split d z hz n) k (D*X) 0)
    (he : Near (localAllowance .split d z hz n) k (E*X) 0) :
    ∃ H : Square d, IsProjection H ∧ X.rank ≤ H.rank + 2*k*n ∧
      ‖D * H‖ ≤ k*z ∧ ‖E * H‖ ≤ k*z := by
  obtain ⟨R,hr,hl⟩ := hd.at_zero
  obtain ⟨S,hs,ht⟩ := he.at_zero
  have hv : R.rank ≤ k*n := by
    change (R.rank:ℝ) ≤ k*(n:ℝ) at hl
    exact_mod_cast hl
  have hw : S.rank ≤ k*n := by
    change (S.rank:ℝ) ≤ k*(n:ℝ) at ht
    exact_mod_cast ht
  obtain ⟨H,hh,hu,h₁,h₂⟩ := trim_both hx hr hs
  exact ⟨H,hh,by rw [Nat.mul_assoc,two_mul];omega,h₁,h₂⟩

end BoundaryDomains.Compiler
