import Theoretical.Inverse.Shortening.ClearTerms
import Theoretical.Inverse.Averages.MeanEstimate
import Theoretical.Inverse.Averages.MeanBuild

/-! # Detecting the original value through a root test -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem count_cancel (A B : Square d) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    badCount B (t+s) ≤ badCount A t + badCount (A-B) s := by
  let D := A-B
  have h : B = A + (-1:ℂ) • D := by unfold D; rw [neg_one_smul]; abel
  conv_lhs => rw [h]
  exact (badCount_add _ _ ht hs).trans
    (Nat.add_le_add_left (count_small_factor D (by norm_num) hs) _)

theorem tree_root_count (r : Tree V) (X : Table V d) (Y : Table r.network.Aux d) (ht : 0 ≤ t) :
    badCount (r.value X) ((1+r.count)*t) ≤
      badCount ((2:ℂ) • r.network.read X Y) t + r.network.charge X Y t := by
  rw [add_mul,one_mul]
  exact (count_cancel _ _ ht (by positivity)).trans
    (Nat.add_le_add (count_expand _ (by norm_num) ht) (tree_charge _ _ _ ht))

variable [Fintype I] (S : I → Term V)

theorem read_mean [IndexOrder I] (Z : Table (V ⊕ Bundle (chains S)) d)
    (U : Table (average S).network.Aux d) (ht : 0 ≤ t) :
    badCount (recorded S Z) ((scale S)⁻¹*(1+(average S).count)*t) ≤
      badCount ((2:ℂ) • (average S).network.read Z U) t +
        (average S).network.charge Z U t := by
  have h := tree_root_count (average S) Z U ht
  rw [average_value] at h
  have hn : (scale S:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos S).ne'
  have he := badCount_scalar_le ((scale S:ℂ) • recorded S Z)
    (scale S:ℂ)⁻¹ (show 0 ≤ (1+((average S).count:ℝ))*t by positivity)
  rw [inv_smul_smul₀ hn,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos S)] at he
  rw [mul_assoc]
  exact he.trans h

theorem scale_output (M : Square d) (ht : 0 ≤ t) :
    badCount ((2:ℂ) • (scale S:ℂ) • M) (buildPrice S*t) ≤ badCount M t := by
  rw [smul_smul]
  have h := badCount_scalar_le M ((2:ℂ) * (scale S:ℂ)) ht
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos S),
    Complex.norm_ofNat] at h
  exact h

end BoundaryDomains.Short
