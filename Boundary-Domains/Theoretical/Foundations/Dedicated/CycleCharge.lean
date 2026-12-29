import Theoretical.Foundations.Dedicated.ActiveTrace

/-! # One charge for each of the odd cycle's oriented edges -/

noncomputable section
namespace BoundaryDomains.Dedicated

open Matrix Finset Filter BoundaryDomains.Cycle
open scoped Matrix Classical Topology

theorem cycle_edges (k : ℕ) (c : ℝ) :
    (∑ v, ∑ u, if edges k u v then c else 0) = (2*k+1:ℝ)*c := by
  have hi (i : Fin (k+1)) :
      (∑ v, if edges k (.inl i) v then c else 0) = if i = 0 then c else 0 := by
    by_cases h : i = 0
    · simp [Fintype.sum_sum_type,edges,h]
    · simp [Fintype.sum_sum_type,edges,h]
  have hj (j : Fin k) :
      (∑ v, if edges k (.inr j) v then c else 0) = c+c := by
    have h : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
    have hc (i : Fin (k+1)) :
        (if edges k (.inr j) (.inl i) then c else 0) =
          (if i = j.castSucc then c else 0) + (if i = j.succ then c else 0) := by
      by_cases he : i = j.castSucc
      · simp [edges,he,h]
      simp [edges,he]
    rw [Fintype.sum_sum_type]
    simp only [hc,sum_add_distrib]
    simp [edges]
  rw [sum_comm,Fintype.sum_sum_type]
  simp only [hi,hj,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem cycle_charge {k d : ℕ} {P : Table (Vertex k) d} (hd : 0 < d)
    (hp : ∀ v, IsProjection (P v)) :
    0 ≤ traceError (edges k) P ∧ traceError (edges k) P ≤ (2*k+1:ℝ) := by
  refine ⟨?_,(div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr ?_⟩
  · refine div_nonneg (sum_nonneg fun v _ => sum_nonneg fun u _ => ?_) (by positivity)
    split
    · rw [← Saturation.pair_as_trace (hp u)]
      exact Bounds.overlap_nonneg (hp u) (hp v)
    · exact le_refl _
  rw [← cycle_edges]
  refine sum_le_sum fun v _ => sum_le_sum fun u _ => ?_
  split
  · rw [← Saturation.pair_as_trace (hp u)]
    apply (Bounds.overlap_le (hp u) (hp v)).trans
    have ht : (P u).rank ≤ d := by simpa using Matrix.rank_le_card_width (P u)
    exact_mod_cast ht
  · exact le_refl _

end BoundaryDomains.Dedicated
