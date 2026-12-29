import Statement.Foundations.Saturation.ArenaGraph
import Theoretical.Foundations.Correction.GeneralCap
import Theoretical.Foundations.Tables.Endpoints

/-! # A supplied clique partition bounds the limiting score -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable [Fintype V]

theorem HasPartition.rank_cap (h : HasPartition X m) {M : Table V d}
    (hz : 0 ≤ z) (hw : (Fintype.card V:ℝ)*z < 1) (hm : Fits F X.Adj z M) :
    totalRank M ≤ m*d := by
  obtain ⟨c,_,hc⟩ := h
  have he (i : Fin m) :
      totalRank (fun u : {v // c v = i} => M u) ≤ d := by
    have hw' : (Fintype.card {v // c v = i}:ℝ)*z < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hz) hw
      exact_mod_cast Fintype.card_subtype_le (fun v => c v = i)
    refine Correction.general_cap (F := F) hz hw' ⟨fun _ => hm.proj _,fun _ => hm.coeff _,?_⟩
    intro u v huv
    exact hm.edge _ _ (hc _ _ (fun ht => huv (Subtype.ext ht)) (u.property.trans v.property.symm))
  rw [totalRank,← Fintype.sum_fiberwise c (fun u => (M u).rank)]
  exact (sum_le_sum (s := univ) (fun i _ => he i)).trans_eq (by simp)

theorem HasPartition.window (h : HasPartition X m) (hz : 0 ≤ z)
    (hw : (Fintype.card V:ℝ)*z < 1) : envelope F X.Adj z ≤ m := by
  refine envelope_le hz fun d hd P hp => ?_
  exact (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr (by exact_mod_cast h.rank_cap hz hw hp)

theorem HasPartition.soft_le (h : HasPartition X m) (F : Coeff) : soft F X.Adj ≤ m := by
  have hs : 0 < (Fintype.card V:ℝ)+1 := by positivity
  refine (soft_le_envelope F _ (inv_pos.mpr hs)).trans (h.window (inv_pos.mpr hs).le ?_)
  rw [← div_eq_mul_inv,div_lt_iff₀ hs]
  linarith

end BoundaryDomains.Saturation
