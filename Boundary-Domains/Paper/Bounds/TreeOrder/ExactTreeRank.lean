import Paper.Bounds.TreeOrder.FiniteGramTree
import Theoretical.Bounds.TreeOrder.UnrestrictedLength

/-! # The exact tree minimum over the real and complex fields -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open scoped Classical

open SimpleGraph Matrix Finset
open scoped ComplexOrder

variable {α ι : Type} [Fintype α] {T : SimpleGraph α}
  {s : α → Finset ι} {M : α → Matrix ι ι ℂ} {F : Coeff}

theorem exact_tree_rank (hF : F = .real ∨ F = .complex) (ht : T.IsTree)
    (hc : ∀ i, (T.induce {v | i ∈ s v}).Connected)
    (hf : ∀ v, Entries F (principal (s v) (M v)))
    (hpos : ∀ v, (principal (s v) (M v)).PosSemidef)
    (he : ∀ u v, T.Adj u v → ∀ i ∈ s u, i ∈ s v →
      ∀ l ∈ s u, l ∈ s v → M u i l = M v i l) :
    IsLeast {m : ℕ | ∃ Z : Matrix (Fin m) ι ℂ, Entries F Z ∧
      ∀ v, ∀ i ∈ s v, ∀ l ∈ s v, (Zᴴ*Z) i l = M v i l}
        (univ.sup fun v => (principal (s v) (M v)).rank) := by
  let d := univ.sup fun v => (principal (s v) (M v)).rank
  obtain ⟨f,hu,hne,hp⟩ := connected_order ht.connected
  have hv := visit_compatible ht.isAcyclic hc hf hpos he hne hp
  have hb : ∀ v, ∃ B : Matrix (Fin d) ι ℂ, Entries F B ∧
      ∀ i ∈ s v, ∀ l ∈ s v, (Bᴴ*B) i l = M v i l := by
    intro v
    obtain ⟨Z,hz,hg⟩ := continuous_bag hF (hpos v) (hf v)
      (show (principal (s v) (M v)).rank ≤ d from
        Finset.le_sup (f := fun a => (principal (s a) (M a)).rank) (mem_univ v))
    exact pad_factor hz hg
  choose B hB hg using hb
  refine ⟨?_,?_⟩
  · obtain ⟨Z,hz,hm⟩ := glue_factors (F := F) (s ∘ f) (B ∘ f) (Fintype.card α)
      (fun j _ => hB (f j)) (by
        intro j hj hj'
        obtain ⟨p,hp',hinc,hsep⟩ := hv.parent j hj hj'
        refine ⟨p,hp',hinc,fun i hi hip l hl hlp => ?_⟩
        exact (hg (f p) i hip l hlp).trans ((hsep i hi hip l hl hlp).trans
          (hg (f j) i hi l hl).symm))
    refine ⟨Z,hz,?_⟩
    intro v i hi l hl
    obtain ⟨j,hj,rfl⟩ := hu v
    exact (hm j hj i hi l hl).trans (hg _ i hi l hl)
  · rintro m ⟨Y,hY,h⟩
    rw [← visit_height hu]
    exact rank_bag (F := F) ⟨Y,hY,fun j _ => h (f j)⟩

end BoundaryDomains.Bounds.Bag
