import Theoretical.Inverse.RationalAnswers.JoinAnswers

/-! # A rational measurement table with any prescribed cross accuracy -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

open Filter Topology

theorem rational_answers {f : Fin n → Square d} (hf : Perfect G f)
    (ht : 0 < t) :
    ∃ g : Fin n → Square (d+d), Measurements G g ∧ (∀ i, Entries .rational (g i)) ∧
      ∀ a ∈ G.cross, ‖g a.1*g a.2‖ < t := by
  have hr := hf.doubled
  obtain ⟨g,hg,hg'⟩ := measurement_limit (G:=G) (f:=fun i => realify (f i))
    ⟨hr.proj,hr.complete,hr.within⟩ (fun _ => double_entries _)
  have hx : ∀ᶠ j in atTop, ∀ a ∈ G.cross, ‖g j a.1*g j a.2‖ < t := by
    refine eventually_all.mpr fun a => ?_
    by_cases ha : a ∈ G.cross
    · have he := ((hg a.1).mul (hg a.2)).norm
      rw [hr.across a ha,norm_zero] at he
      exact (he.eventually (gt_mem_nhds ht)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (ha h).elim
  obtain ⟨j,⟨hj,he⟩,hx'⟩ := (hg'.and hx).exists
  exact ⟨g j,hj,he,hx'⟩

end BoundaryDomains.Payment
