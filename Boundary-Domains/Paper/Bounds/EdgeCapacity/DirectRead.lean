import Paper.Bounds.EdgeCapacity.PivotAxis

/-! # All axes in the given physical order from one coordinate column -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {J L : Type} [Fintype J] {S : ProductList L J} {d s r : ℕ} {F : Coeff}
  {T : Table (Network S) d} {U : Table (Port (Option J) L) d}

theorem axes_from_left (hT : Full (layout S) F T)
    (h : Display (layout S) F s (T ∘ rail) (T ∘ test) U)
    (hs : Fintype.card J = r^2) (hc : coordinate (T (leftNode S))) :
    ∀ i : Stage J, ∃ A : Block ℂ d s, Entries F A ∧ Aᴴ*A = 1 ∧ plane A = T (rail i) := by
  obtain ⟨A,fa,ha,he⟩ := pivot_basis h hs hc
  have link (i : Option J) : ∃ W, AxisMap (T (rail (some i))) (T (rail none)) W ∧
      Entries F W := by
    obtain ⟨W,hw,fw,-⟩ := (decode_pair (hT.linked (.inr (.inl i)))).2.2
    exact ⟨W,hw,fw⟩
  obtain ⟨W,hw,fw⟩ := link (some S.pivot)
  obtain ⟨hb,hb'⟩ := next_axis hw ha he
  have fb := fw.mul fa
  rintro (_ | i)
  · exact ⟨W*A,fb,hb,hb'⟩
  · obtain ⟨V,hv,fv⟩ := link i
    exact ⟨Vᴴ*(W*A),fv.star.mul fb,next_axis hv.adjoint hb hb'⟩

/-- The coordinate left endpoint and the square list length allow all
columns to be recovered at the given order. -/
theorem read_at_order [Nontrivial J] (h : Full (layout S) F T)
    (hs : Fintype.card J = r^2) (hc : coordinate (T (leftNode S))) :
    ∃ (m : ℕ) (Z : Stage J → Block ℂ d m) (X : Table L m),
      Box F Z ∧ Action F S X ∧ d = (Fintype.card J+2)*m ∧
      T (leftNode S) = flat (Fintype.card J) (leftCol S Z X) ∧
      T (rightNode S) = flat (Fintype.card J+1) (rightCol S Z X) := by
  obtain ⟨U,hu⟩ := read_diagram h
  obtain ⟨Z,X,hz,hx,ht⟩ := display_tuple hu (axes_from_left h hu hs hc)
  refine ⟨_,Z,X,hz,hx,stage_order hz,?_,?_⟩
  · rw [← left_length S]
    exact ht (.inr false)
  · rw [← right_length S]
    exact ht (.inr true)

end BoundaryDomains.Bounds.Capacity
