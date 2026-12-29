import Paper.Bounds.GramTree.TreeGram
import Theoretical.Bounds.TreeOrder.ParentPath

/-! # Gram completion from a finite tree and agreement on adjacent bags -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open scoped Classical

open SimpleGraph Matrix Finset
open scoped ComplexOrder

variable {α ι : Type} [Fintype α] {T : SimpleGraph α}
  {s : α → Finset ι} {M : α → Matrix ι ι ℂ} {F : Coeff}

theorem visit_height {f : ℕ → α} {n : ℕ} (hu : ∀ v, ∃ j < n, f j = v) :
    height (s ∘ f) (M ∘ f) n = univ.sup fun v => (principal (s v) (M v)).rank := by
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun v _ => ?_)
  · exact Finset.le_sup (f := fun v => (principal (s v) (M v)).rank) (mem_univ (f j))
  · obtain ⟨j,hj,rfl⟩ := hu v
    exact Finset.le_sup (f := fun k => (principal (s (f k)) (M (f k))).rank) (mem_range.mpr hj)

theorem finite_tree_gram (meyer : MeyerDiagonal) (ht : T.IsTree)
    (hc : ∀ i, (T.induce {v | i ∈ s v}).Connected)
    (hf : ∀ v, Entries F (principal (s v) (M v)))
    (hpos : ∀ v, (principal (s v) (M v)).PosSemidef)
    (he : ∀ u v, T.Adj u v → ∀ i ∈ s u, i ∈ s v →
      ∀ l ∈ s u, l ∈ s v → M u i l = M v i l) :
    let h := univ.sup fun v => (principal (s v) (M v)).rank
    ∃ d, IsLeast {m : ℕ | ∃ Z : Matrix (Fin m) ι ℂ, Entries F Z ∧
      ∀ v, ∀ i ∈ s v, ∀ l ∈ s v, (Zᴴ*Z) i l = M v i l} d ∧
        h ≤ d ∧ d ≤ h + extra F := by
  obtain ⟨f,hu,hne,hp⟩ := connected_order ht.connected
  obtain ⟨d,⟨⟨Z,hZ,hg⟩,hl⟩,hd⟩ :=
    tree_gram meyer (visit_compatible ht.isAcyclic hc hf hpos he hne hp)
  rw [visit_height hu] at hd
  refine ⟨d,⟨⟨Z,hZ,?_⟩,?_⟩,hd⟩
  · intro v
    obtain ⟨j,hj,rfl⟩ := hu v
    exact hg j hj
  · rintro m ⟨Y,hY,hm⟩
    exact hl ⟨Y,hY,fun j _ => hm (f j)⟩

theorem tree_width {V : Type} (column : ι → V) {k r : ℕ}
    (hk : ∀ j, ((s j).image column).card ≤ k+1)
    (hr : ∀ j, ∀ v ∈ (s j).image column, ((s j).filter fun i => column i = v).card ≤ r) :
    (univ.sup fun v => (principal (s v) (M v)).rank) ≤ (k+1)*r := by
  refine Finset.sup_le fun v _ => ?_
  have h := rank_width (s := fun _ => s v) (M := fun _ => M v) (n := 1)
    column (fun _ _ => hk v) (fun _ _ => hr v)
  exact (Finset.le_sup (f := fun _ : ℕ => (principal (s v) (M v)).rank)
    (mem_range.mpr (Nat.zero_lt_succ 0))).trans h

end BoundaryDomains.Bounds.Bag
