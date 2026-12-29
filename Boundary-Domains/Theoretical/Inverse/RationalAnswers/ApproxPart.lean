import Theoretical.Inverse.RationalAnswers.RationalJoint
import Theoretical.Inverse.RationalAnswers.ReportPart

/-! # Approximating an orthogonal family in one question -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

open Filter Topology

theorem family_limit (s : Finset I) {f : I → Square d} (hf : Resolved s f)
    (hr : ∀ i ∈ s, Entries .real (f i)) :
    ∃ g : ℕ → I → Square d,
      (∀ i ∈ s, Tendsto (fun j => g j i) atTop (𝓝 (f i))) ∧
      ∀ᶠ j in atTop, Resolved s (g j) ∧ ∀ i ∈ s, Entries .rational (g j i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => f,by simp,Eventually.of_forall fun _ =>
      ⟨⟨by simp,by simp⟩,by simp⟩⟩
  | @insert i s hi ih =>
    have ha : Resolved s f :=
      ⟨fun a h => hf.proj a (mem_insert_of_mem h),fun a h b g =>
        hf.apart a (mem_insert_of_mem h) b (mem_insert_of_mem g)⟩
    obtain ⟨g,hg,hg'⟩ := ih ha (fun a h => hr a (mem_insert_of_mem h))
    let S := fun j => ∑ a ∈ s, g j a
    have hs : Tendsto S atTop (𝓝 (∑ a ∈ s, f a)) := tendsto_finsetSum _ hg
    have hp := hf.proj i (mem_insert_self _ _)
    have he : (∑ a ∈ s, f a)*f i=0 := by
      rw [Finset.sum_mul]
      exact sum_eq_zero fun a h => hf.apart a (mem_insert_of_mem h) i (mem_insert_self _ _)
        (ne_of_mem_of_not_mem h hi)
    obtain ⟨v,hv,hv'⟩ := rational_projection hp (hr i (mem_insert_self _ _))
    obtain ⟨hl,hu⟩ := avoid_limit hp he hv hs
    refine ⟨fun j => Function.update (g j) i (avoid (v j) (S j)),?_,?_⟩
    · intro a h
      rcases mem_insert.mp h with rfl|h
      · simpa using hl
      · simp only [Function.update_of_ne (ne_of_mem_of_not_mem h hi)]
        exact hg a h
    · filter_upwards [hg',hv',hu] with j hj ht hu'
      have hc := hj.1.total
      refine ⟨Resolved.insert hi hj.1 (avoid_proj ht.1 hc hu') (avoid_left _ hc),?_⟩
      intro a h
      rcases mem_insert.mp h with rfl|h
      · rw [Function.update_self]
        exact avoid_field ht.2.2 (Entries.sum s hj.2)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem h hi)]
        exact hj.2 a h

end BoundaryDomains.Payment
