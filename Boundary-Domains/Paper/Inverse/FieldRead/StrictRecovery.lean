import Paper.Inverse.FieldRead.FieldDecode
import Theoretical.Inverse.FieldCounts.FieldRows
import Paper.Inverse.Recovery.RankRecovery

/-! # Rank recovery on one amplified copy of the whole system -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

open Factor Program

theorem strict_recovery {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (hp : Fits F (sharpEdge L) 0 (Sum.elim P X)) :
    ∃ Y : Table V (m*copies F), Feasible F Y ∧ ∀ j,
      (X j).rank*copies F + ((L j).value Y).rank ≤
        m*copies F + 2^53 * (missing L P j*copies F) := by
  obtain ⟨T,W,ht,⟨B⟩,he,hw⟩ := input_at_order hp (Nat.mul_assoc 11 m _)
  obtain ⟨Y,hc,hf,ha⟩ := field_decode (sharp_control ht) B
  refine ⟨tuple Y.var,hf,fun j => ?_⟩
  have hz := row_charge .split T (le_refl (0:ℝ)) j
  have hv := B.repaired.frame_near _ (hz.private_base (active_w L j))
  have hh := (ha j).recovered_rank (le_refl 0) (by norm_num) ht hc
    (private_complement ht B.repaired hz hv)
  rwa [mul_zero,badCount_at_zero,hw,scaled_missing (Nat.mul_assoc 11 m _).symm he] at hh

theorem strict_sum [Fintype J] {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (hp : Fits F (sharpEdge L) 0 (Sum.elim P X)) :
    ∃ Y : Table V (m*copies F), Feasible F Y ∧
      totalRank X*copies F + shortCount L Y 0 ≤
        Fintype.card J * (m*copies F) + 2^53 * (totalLoss L P*copies F) := by
  obtain ⟨Y,hy,he⟩ := strict_recovery hp
  refine ⟨Y,hy,?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_mul] at hh
  simp only [shortCount,badCount_at_zero]
  exact hh

end BoundaryDomains.Compiler
