import Theoretical.Inverse.RationalAnswers.FillPart
import Theoretical.Inverse.RationalAnswers.StartReal

/-! # One simultaneous rational approximation for every question -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

open Filter Topology

theorem measurement_limit {f : Fin n → Square d} (hf : Measurements G f)
    (hr : ∀ i, Entries .real (f i)) :
    ∃ g : ℕ → Fin n → Square d,
      (∀ i, Tendsto (fun j => g j i) atTop (𝓝 (f i))) ∧
      ∀ᶠ j in atTop, Measurements G (g j) ∧ ∀ i, Entries .rational (g j i) := by
  choose u hu hv using fun a => complete_limit (G.answers a) (hf.question a)
    (fun i _ => hr i) (hf.complete a)
  have hm (i : Fin n) : i ∈ G.answers (G.owner i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  let g := fun j i => u (G.owner i) j i
  refine ⟨g,fun i => hu _ i (hm i),?_⟩
  filter_upwards [eventually_all.mpr hv] with j hj
  refine ⟨⟨fun i => (hj _).1.proj _ (hm i),?_,?_⟩,fun i => (hj _).2.1 i (hm i)⟩
  · intro a
    refine (sum_congr rfl ?_).trans (hj a).2.2
    intro i hi
    unfold g
    rw [(mem_filter.mp hi).2]
  · intro a ha
    have he := (mem_filter.mp ha).2
    unfold g
    rw [he.2]
    exact (hj _).1.apart _ (mem_filter.mpr ⟨mem_univ _,he.2⟩) _ (hm a.2) he.1.ne

end BoundaryDomains.Payment
