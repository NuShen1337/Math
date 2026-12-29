import Theoretical.Bounds.Diagram.PanelElim
import Statement.Bounds.Panel.PanelDisplay
import Paper.Bounds.Panel.RankPair

/-! # Recovering all column equations and the common physical order -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

variable [Fintype I] {D : Diagram I R K} {T : Table (Node I R K) d}

theorem read_diagram (h : Full D F T) :
    ∃ U : Table R d, Display D F (T (rail none)).rank (T ∘ rail) (T ∘ test) U := by
  choose U hu hf hg using fun r => (decode_pair (h.linked (.inl r))).2.2
  refine ⟨U,h.axis_clique,h.axis_clique.full_iff.mp h.main,fun i => h.fits.coeff _,?_,
    fun j => h.fits.proj _,fun j => h.fits.coeff _,?_,?_,hu,hf,?_,?_⟩
  · rintro (_|i)
    · rfl
    · exact (decode_pair (h.linked (.inr (.inl i)))).2.1
  · exact fun j => (decode_pair (h.linked (.inr (.inr j)))).2.1
  · exact fun j => (decode_pair (h.linked (.inr (.inr j)))).1
  · exact fun _ _ he => h.exclude he
  · intro r σ j he
    have e := hg r σ
    rw [Function.comp_apply,place_answer] at e
    exact (congrArg (fun x => x * T (test j)) e.symm).trans (h.link_port he)

end BoundaryDomains.Bounds.Panels
