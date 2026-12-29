import Theoretical.Foundations.Padded.PaddedSize
import Paper.Foundations.Packing.JoinBounds
import Theoretical.Foundations.Padded.StripClique
import Theoretical.Foundations.Clipping.Multiplicity

/-! # An upper bound throughout the prescribed window -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable [Fintype V] {e : ℕ}

theorem padding_fraction (hz : 0 ≤ z) (hn : 4*((k:ℝ)+p)*z ≤ 1) :
    (p:ℝ)*z ≤ 1/2 ∧ 0 ≤ z/(1-p*z) ∧ 4*(k:ℝ)*(z/(1-p*z)) ≤ 1 := by
  have hp : (p:ℝ)*z ≤ 1/2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hz]
  have he : 0 < 1-p*z := by linarith
  refine ⟨hp,div_nonneg hz he.le,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ he]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hz]

theorem Constant.base_fraction (c : Constant X m (Effective.Halt e)) (hz : 0 ≤ z)
    (hn : 4*(baseSize X m:ℝ)*z ≤ 1) :
    z < 1 ∧ 0 ≤ z/(1-z) ∧ 16*(Fintype.card V:ℝ)*(z/(1-z)) ≤ 1 := by
  have hv : 8*(Fintype.card V:ℝ)+1 ≤ baseSize X m := by exact_mod_cast c.size_bound
  have hm := mul_le_mul_of_nonneg_right hv hz
  have hx : z < 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) hz]
  have he : 0 < 1-z := by linarith
  refine ⟨hx,div_nonneg hz he.le,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ he]
  nlinarith

theorem Constant.octuple (c : Constant X m (Effective.Halt e)) (hz : 0 ≤ z)
    (hn : 16*(Fintype.card V:ℝ)*z ≤ 1) :
    envelope .complex (Clip.repeatGraph X 8).Adj z ≤ capValue m (Effective.Halt e) := by
  rw [Clip.envelope_repeat _ _ _ hz,capValue]
  norm_num only [Nat.cast_ofNat]
  split
  · exact mul_le_mul_of_nonneg_left (c.upper _ hz hn) (by norm_num)
  · rename_i hh
    linarith [c.no hh _ hz hn]

theorem Constant.base_cap (c : Constant X m (Effective.Halt e)) (hz : 0 ≤ z)
    (hn : 4*(baseSize X m:ℝ)*z ≤ 1) :
    envelope .complex (base X m).Adj z ≤ capValue m (Effective.Halt e) := by
  obtain ⟨hs,hz',hn'⟩ := c.base_fraction hz hn
  exact join_cap hz hs (c.octuple hz' hn') (by simpa only [Fintype.card_fin] using c.cap_side)

theorem Constant.padded_cap (c : Constant X m (Effective.Halt e)) (p : ℕ) (hz : 0 ≤ z)
    (hn : 4*((baseSize X m:ℝ)+p)*z ≤ 1) :
    envelope .complex (padded X m p).Adj z ≤ capValue m (Effective.Halt e) := by
  obtain ⟨hp,hz',hn'⟩ := padding_fraction hz hn
  apply strip_cap hz _ _ c.cap_floor
  · simpa only [Fintype.card_fin] using hp
  · simpa only [Fintype.card_fin] using c.base_cap hz' hn'

end BoundaryDomains.Saturation
