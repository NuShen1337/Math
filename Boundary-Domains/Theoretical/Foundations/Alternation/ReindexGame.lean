import Statement.Foundations.Alternation.GameTable
import Theoretical.Foundations.Alternation.Transfer

/-! # Preserving a packing problem under finite relabeling -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable [Fintype V]

theorem by_number (G : SimpleGraph V) :
    ∃ f : Gᶜ →g (labelGraph G)ᶜ, ∃ g : (labelGraph G)ᶜ →g Gᶜ, Function.LeftInverse g f := by
  let e := Fintype.equivFin V
  refine ⟨⟨e,?_⟩,⟨e.symm,?_⟩,e.left_inv⟩
  · intro u v huv
    obtain ⟨hne,he⟩ := (G.compl_adj _ _).mp huv
    refine ((labelGraph G).compl_adj _ _).mpr ⟨e.injective.ne hne,?_⟩
    change ¬ G.Adj (e.symm (e u)) (e.symm (e v))
    simpa using he
  · intro u v huv
    obtain ⟨hne,he⟩ := ((labelGraph G).compl_adj _ _).mp huv
    exact (G.compl_adj _ _).mpr ⟨e.symm.injective.ne hne,he⟩

theorem label_optimum (F : Coeff) (G : SimpleGraph V) (d : ℕ) :
    optimum F (labelGraph G).Adj d 0 = optimum F G.Adj d 0 := by
  obtain ⟨f,g,_⟩ := by_number G
  exact (three_parameters g f).2.2 F d

end BoundaryDomains.Flips
