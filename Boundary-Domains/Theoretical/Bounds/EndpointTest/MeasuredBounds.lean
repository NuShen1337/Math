import Theoretical.Bounds.Diagram.MissingPair
import Theoretical.Bounds.Diagram.PanelElim
import Theoretical.Foundations.Reader.ReaderBlock
import Statement.Bounds.EdgeCapacity.ReadingData

/-! # The finite graph and the exact meaning of its clique requirements -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem full_iff_sums [Fintype I] {D : Diagram I J L} (T : Table (Node I J L) d) :
    Full D F T ↔ Fits F (net D).Adj 0 T ∧ (∑ i, T (rail i)) = 1 ∧
      ∀ l p, (∑ j, T (Panels.place D l (Reader.block p j))) = 1 := by
  constructor
  · intro h
    refine ⟨h.fits,h.axis_clique.full_iff.mp h.main,fun l p => ?_⟩
    exact (Reader.reader_clique (h.linked l).fits p).full_iff.mp (h.parts l p)
  · rintro ⟨h,hu,hv⟩
    refine ⟨h,?_,?_⟩
    · have hc := Reader.from_edges h (rail (I := I) (R := J) (K := L))
        fun i j hn => directed_adj D (Or.inl ⟨i,j,hn,rfl,rfl⟩)
      exact hc.full_iff.mpr hu
    · intro l p
      have he : Fits F Reader.edge 0 (T ∘ Panels.place D l) := by
        exact ⟨fun _ => h.proj _,fun _ => h.coeff _,fun x y e =>
          h.edge _ _ (directed_adj D (Or.inr (Or.inl ⟨l,x,y,e,rfl,rfl⟩)))⟩
      exact (Reader.reader_clique he p).full_iff.mpr (hv l p)

theorem edge_network [Fintype L] [Fintype J] (S : ProductList L J) :
    Finite (Network S) ∧ leftNode S ≠ rightNode S ∧
      ¬(net (layout S)).Adj (leftNode S) (rightNode S) ∧
      ∀ x y, (closedNet (layout S) (.inr false) (.inr true)).Adj x y ↔
        (net (layout S)).Adj x y ∨ (x = leftNode S ∧ y = rightNode S) ∨
        (x = rightNode S ∧ y = leftNode S) := by
  exact ⟨inferInstance,by simp [leftNode,rightNode,test],missing_edge _ _ _,
    edge_deletion _ (by simp)⟩

end BoundaryDomains.Bounds.Capacity
