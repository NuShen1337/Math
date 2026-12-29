import Paper.Bounds.TwoIdeals.FadingRank
import Paper.Bounds.TwoIdeals.TwoSided

/-! # Strict inclusion and failure of uniform closedness -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}
variable {A B : Family D}

theorem cutoff (ht : Tendsto (fun i => ‖A.val i‖) (D.ω : Filter D.index) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : Family D, D.null B.val ∧ ∀ i, ‖A.val i-B.val i‖ < ε := by
  let Y : D.Rows := fun i => if ‖A.val i‖ < ε then 0 else A.val i
  obtain ⟨c,hc⟩ : ∃ c : ℝ, ∀ i, ‖A.val i‖ ≤ c := A.property
  have hy (i) : ‖Y i‖ ≤ c := by
    unfold Y
    split
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hc i)
    · exact hc i
  refine ⟨⟨Y,c,hy⟩,?_,?_⟩
  · unfold Tower.null
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (gt_mem_nhds he)] with i hi
    rw [show Y i = 0 from ite_eq_left hi]
    simp
  · intro i
    change ‖A.val i-Y i‖ < ε
    unfold Y
    split
    · next h => rwa [sub_zero]
    · rwa [sub_self,norm_zero]

theorem strict_ideals (t : D.index → ℕ) (ht : Tendsto t (D.ω : Filter D.index) atTop) :
    ∃ I J : Ideal (Family D), I < J ∧ I.IsTwoSided ∧ J.IsTwoSided ∧
      (∀ A : Family D, A ∈ I ↔ D.null A.val) ∧
      (∀ A : Family D, A ∈ J ↔ TraceNull A) ∧
      (∀ A : Family D, A ∈ I → star A ∈ I) ∧
      (∀ A : Family D, A ∈ J → star A ∈ J) ∧
      ∃ A : Family D, A ∈ J ∧ A ∉ I ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : Family D, B ∈ I ∧ ∀ i, ‖A.val i-B.val i‖ < ε := by
  obtain ⟨I,J,hij,hI,hJ,hi,hj,ha,hb⟩ := two_ideals D
  obtain ⟨A,hA,hh,_,hn⟩ := fading_rank t ht
  have hu : A ∉ I := mt (hi A).mp hh
  have hv : A ∈ J := (hj A).mpr hA
  refine ⟨I,J,lt_of_le_not_ge hij (fun h => hu (h hv)),hI,hJ,hi,hj,ha,hb,A,hv,hu,?_⟩
  intro ε he
  obtain ⟨B,hB,hd⟩ := cutoff hn he
  exact ⟨B,(hi B).mpr hB,hd⟩

end BoundaryDomains.Bounds.TwoIdeals
