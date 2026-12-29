import Statement.Foundations.Attained.OddTarget
import Theoretical.Foundations.Alternation.Transfer

/-! # Exact row scores under explicit rectangular numbering -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem oddThree_size : oddThree.n = 10 := by
  simp only [oddThree,PairsOfFive,Fintype.card_coe,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin]
  decide

theorem rectangular {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (e : W ≃ V)
    (F : Coeff) (d : ℕ) : optimum F (G.comap e).Adj d 0 = optimum F G.Adj d 0 := by
  refine (three_parameters (G := G.comap e) (H := G) ⟨e,?_⟩ ⟨e.symm,?_⟩).2.2 F d
  · intro u v h
    obtain ⟨hne,hn⟩ := ((G.comap e).compl_adj _ _).mp h
    exact (G.compl_adj _ _).mpr ⟨e.injective.ne hne,hn⟩
  · intro u v h
    obtain ⟨hne,hn⟩ := (G.compl_adj _ _).mp h
    refine ((G.comap e).compl_adj _ _).mpr ⟨e.symm.injective.ne hne,?_⟩
    change ¬G.Adj (e (e.symm u)) (e (e.symm v))
    simpa using hn

theorem game_order (X Y : Graph) (d : ℕ) :
    (gameGraph X Y).S d 0 = optimum .complex (game X.G Y.G).Adj d 0 :=
  rectangular (game X.G Y.G) finProdFinEquiv.symm .complex d

end BoundaryDomains.Attained
