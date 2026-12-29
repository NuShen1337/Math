import Theoretical.Inverse.Repair.Moves
import Theoretical.Inverse.Repair.CompleteClique

/-! # The full-rank cap and a simultaneous orthogonal repair of an eleven-clique -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {P : Table Axis d} {V₀ : Forms.Frame (11*d)} {B : Square (11*d)}

theorem repair_clique (h : Fits F (fun i j : Axis => i ≠ j) z P) (hz : 10*z < 1) :
    ∃ Q : Table Axis d, Clique Q ∧ (∀ i, (Q i).rank = (P i).rank) ∧
      ∀ i, ‖P i - Q i‖ ≤ 20*z := by
  obtain ⟨U,B,R,hu,hb,hr,hv⟩ := polar_columns (synth P)
  have ht := no_leak h hz hu hb
  exact ⟨_,corrected_clique h.proj ht,corrected_rank h.proj ht,corrected_close h ht hr hv⟩

theorem clique_cap (h : Fits F (fun i j : Axis => i ≠ j) z P) (hz : 10*z < 1) :
    totalRank P ≤ d := by
  obtain ⟨Q,hq,he,-⟩ := repair_clique h hz
  have ht := complement_size hq
  have hr : totalRank Q = totalRank P := by simp only [totalRank,he]
  omega

theorem fill_clique (h : Fits F (fun i j : Axis => i ≠ j) z P) (hz : 10*z < 1) (k : Axis) :
    ∃ Q : Table Axis d, Clique Q ∧ (∑ i, Q i) = 1 ∧
      ∀ i, ∃ R : Square d, IsProjection R ∧ R.rank + totalRank P ≤ d ∧
        ‖Q i - P i - R‖ ≤ 20*z := by
  obtain ⟨T,ht,he,hn⟩ := repair_clique h hz
  have hr : totalRank T = totalRank P := by simp only [totalRank,he]
  have hc := complement_size ht
  refine ⟨_,complete_clique ht k,complete_sum T k,fun i => ?_⟩
  rw [completeAt]
  split
  · refine ⟨_,complement_proj ht,by omega,?_⟩
    rw [sub_right_comm,add_sub_cancel_right,norm_sub_rev]
    exact hn _
  · refine ⟨0,projection_zero d,by rw [rank_zero];omega,?_⟩
    rw [sub_zero,norm_sub_rev]
    exact hn _

end BoundaryDomains.Compiler
