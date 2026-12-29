import Theoretical.Inverse.Cells.Movements
import Theoretical.Inverse.LocalEstimates.Comparisons

/-! # Reading relative ranks from the two swaps of a reader -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

variable {W : Panels d} {H : Square d} {T : Question d}

theorem Related.one_rank (h : Related a W) (ht : Permits a 25670) (s : Bool) :
    ((firstAxis W (!s)).rank:ℝ) ≤ (firstAxis W s).rank + a.charge 25670 := by
  have hr := (h.swap s).rev.lower_rank ((h.resolution .r₁).proj (!s,false)) ht
  have hb : (middle W * firstAxis W s * middle W).rank ≤ (firstAxis W s).rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  exact hr.trans (add_le_add_left (Nat.cast_le.mpr hb) _)

theorem Related.rank_error (h : Related a W) (ht : Permits a 25670) :
    |((firstAxis W false).rank:ℝ) - (firstAxis W true).rank| ≤ a.charge 25670 := by
  have h1 := h.one_rank ht false
  have h2 := h.one_rank ht true
  simp only [Bool.not_false,Bool.not_true] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem average_rank {Y : Table Axis (11*m)} (hf : totalRank Y = 11*m) {b : ℝ}
    (h : ∀ i, |((Y 0).rank:ℝ)-(Y i).rank| ≤ b) (i : Axis) :
    |((Y i).rank:ℝ)-m| ≤ 2*b := by
  have hm : |∑ j, (((Y 0).rank:ℝ) - (Y j).rank)| ≤ ∑ _ : Axis, b :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h j)
  have hq : ∑ j, ((Y j).rank:ℝ) = 11*m := by exact_mod_cast hf
  rw [Finset.sum_sub_distrib,hq,Finset.sum_const,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hm
  push_cast at hm
  have hi := abs_le.mp (h i)
  rw [abs_le] at hm ⊢
  constructor <;> linarith

end BoundaryDomains.Compiler
