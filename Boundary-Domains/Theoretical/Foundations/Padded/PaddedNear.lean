import Theoretical.Foundations.Padded.PaddedLower
import Theoretical.Foundations.Correction.GeneralCap

/-! # Removing the final clique loses at most one unit in the same order -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable [Fintype V]

theorem remove_padding (X : SimpleGraph V) (m : ℕ) (hd : 0 < d)
    (hz : 0 ≤ z) (hp : (p:ℝ)*z < 1) :
    optimum .complex (padded X m p).Adj d z ≤ optimum .complex (base X m).Adj d z + 1 := by
  obtain ⟨M,hM,he⟩ := optimum_attained .complex (padded X m p).Adj d hz
  obtain ⟨hl,hr,-⟩ := fits_join_iff.mp hM
  have hh : Fits .complex (fun i j : Fin p => i ≠ j) z (fun i => M (.inr i)) :=
    ⟨hr.proj,hr.coeff,fun i j hij => hr.edge _ _ ((SimpleGraph.top_adj i j).mpr hij)⟩
  have ht : totalRank (fun i => M (.inr i)) ≤ d :=
    Correction.general_cap hz (by simpa using hp) hh
  rw [← he,score,totalRank,Fintype.sum_sum_type,Nat.cast_add,add_div]
  exact add_le_add hl.le_optimum ((div_le_one (by positivity : 0 < (d:ℝ))).mpr
    (by exact_mod_cast ht))

end BoundaryDomains.Saturation
