import Theoretical.Foundations.RankObstruction.Integral
import Theoretical.Inverse.Shortening.ShortList

/-! # Zero singular-value count controls every gate of the shortened list -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

open Short

variable {V J : Type} [Fintype J]

theorem numerator_zero_iff (L : J → Expr V) {t : ℝ} (ht : 0 ≤ t)
    (X : BoundaryDomains.Table V d) :
    numerator L t X = 0 ↔ ∀ j, ‖eval X (L j)‖ ≤ t := by
  constructor
  · intro hz j
    obtain ⟨B,hb,hs⟩ := spectral_cut (eval X (L j)) ht
    have hu : B.rank ≤ numerator L t X :=
      hs.trans (Finset.single_le_sum (f:=fun i => badCount (eval X (L i)) t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    have he : B = 0 := by
      by_contra h
      exact (positive_rank_of_ne_zero h).not_ge (hu.trans_eq hz)
    rwa [he,sub_zero] at hb
  intro h
  exact Finset.sum_eq_zero fun i _ => badCount_zero (h i)

theorem short_residuals (L : J → Expr V)
    (h : ∀ t, 0 < t → ∃ d, 0 < d ∧ ∃ X : BoundaryDomains.Table V d,
      Feasible .complex X ∧ ∀ j, ‖eval X (L j)‖ ≤ t) {z : ℝ} (hz : 0 < z) :
    ∃ d, 0 < d ∧ ∃ Y : BoundaryDomains.Table (Wires L) d,
      Feasible .complex Y ∧ ∀ i, ‖eval Y (shorten L i)‖ ≤ z := by
  have hf : 0 < factor L := zero_lt_one.trans_le (factor_one L)
  have ht := div_pos hz hf
  obtain ⟨d,hd,X,hx,he⟩ := h _ ht
  obtain ⟨Y,hy,hu⟩ := short_extension L hx ht.le
  rw [mul_div_cancel₀ _ hf.ne',(numerator_zero_iff L ht.le X).mpr he] at hu
  exact ⟨d,hd,Y,hy,(numerator_zero_iff _ hz.le _).mp (Nat.eq_zero_of_le_zero hu)⟩

end BoundaryDomains.RootTable
