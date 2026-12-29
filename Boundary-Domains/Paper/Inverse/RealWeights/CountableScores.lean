import Statement.Foundations.RefineCuts.RationalAxis
import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences

/-! # The two gaps of a finite graph range over a countable set -/

noncomputable section
namespace BoundaryDomains.Digit

open Effective Finset Filter
open scoped Classical Topology

variable {A : Type} [Alphabet A] {X : Oracle} {W : ℕ → ℝ} {B : ℕ → Prop} {x c : ℝ}

theorem countable_pairs :
    Set.Countable {z : ℝ × ℝ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      z = (strict .complex G.Adj - strict .rational G.Adj,
        soft .complex G.Adj - strict .complex G.Adj)} := by
  let f (n : ℕ) : ℝ × ℝ := ((read n : Effective.Graph).u,(read n : Effective.Graph).v)
  apply (Set.countable_range f).mono
  rintro z ⟨V,hV,G,rfl⟩
  let e := Fintype.equivFin V
  obtain ⟨n,hn⟩ := Alphabet.onto (label G e)
  refine ⟨n,?_⟩
  unfold f
  rw [hn]
  simp only [Graph.u,Graph.v,Graph.A,Clip.gap,label_strict,label_soft]

end BoundaryDomains.Digit
