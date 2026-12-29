import Theoretical.Bounds.TreeOrder.VisitTree
import Statement.Bounds.GramTree.BagCompletion

/-! # A connected column support meets the earlier bags through the parent -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open scoped Classical

open SimpleGraph Finset Matrix
open scoped ComplexOrder

variable {α ι : Type} {T : SimpleGraph α} {f : ℕ → α} {s : α → Finset ι}
  {n j k : ℕ}

theorem prefix_to_root
    (hp : ∀ m < n, 0 < m → ∃ p < m, T.Adj (f p) (f m))
    (hne : ∀ l < j, f l ≠ f j) (hj : j < n) (hk : k < j) :
    ∃ w : T.Walk (f k) (f 0), f j ∉ w.support := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k = 0
    · subst k
      exact ⟨Walk.nil,by simpa using (hne 0 hk).symm⟩
    obtain ⟨p,hp',he⟩ := hp k (hk.trans hj) (Nat.pos_of_ne_zero h0)
    obtain ⟨w,hw⟩ := ih p hp' (hp'.trans hk)
    refine ⟨Walk.cons he.symm w,?_⟩
    rw [Walk.support_cons,List.mem_cons]
    exact not_or.mpr ⟨(hne k hk).symm,hw⟩

theorem parent_in_support {p : ℕ} (ht : T.IsAcyclic)
    (hp : ∀ m < n, 0 < m → ∃ q < m, T.Adj (f q) (f m))
    (hne : ∀ l < j, f l ≠ f j) (hj : j < n) (hk : k < j)
    (hP : p < j) (hadj : T.Adj (f p) (f j)) (w : T.Walk (f j) (f k)) :
    f p ∈ w.support := by
  obtain ⟨u,hu⟩ := prefix_to_root hp hne hj hk
  obtain ⟨v,hv⟩ := prefix_to_root hp hne hj hP
  have hb := isAcyclic_iff_forall_isBridge.mp ht ((T.mem_edgeSet).mpr hadj.symm)
  have h := isBridge_iff_forall_walk_mem_edges.mp hb (w.append (u.append v.reverse))
  rw [Walk.edges_append,List.mem_append] at h
  rcases h with h | h
  · exact w.snd_mem_support_of_mem_edges h
  · have hm := (u.append v.reverse).fst_mem_support_of_mem_edges h
    rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hm
    exact False.elim (hm.elim hu hv)

theorem visit_compatible {F : Coeff} {M : α → Matrix ι ι ℂ}
    (ht : T.IsAcyclic)
    (hc : ∀ i, (T.induce {v | i ∈ s v}).Connected)
    (hf : ∀ v, Entries F (principal (s v) (M v)))
    (hpos : ∀ v, (principal (s v) (M v)).PosSemidef)
    (he : ∀ u v, T.Adj u v → ∀ i ∈ s u, i ∈ s v →
      ∀ l ∈ s u, l ∈ s v → M u i l = M v i l)
    (hne : ∀ j < n, ∀ k < j, f k ≠ f j)
    (hp : ∀ j < n, 0 < j → ∃ p < j, T.Adj (f p) (f j)) :
    Compatible F (s ∘ f) (M ∘ f) n := by
  refine ⟨fun j _ => hf (f j),fun j _ => hpos (f j),?_⟩
  intro j hj hj'
  obtain ⟨p,hp',hadj⟩ := hp j hj hj'
  refine ⟨p,hp',?_,fun i hi hip l hl hlp => he _ _ hadj i hip hi l hlp hl⟩
  rintro i hi ⟨k,hk,hki⟩
  obtain ⟨w⟩ := hc i ⟨f j,hi⟩ ⟨f k,hki⟩
  let e := (SimpleGraph.Embedding.induce (G := T) {v | i ∈ s v}).toHom
  have hm := parent_in_support ht hp (hne j hj) hj hk hp' hadj (w.map e)
  have hs : f p ∈ List.map e w.support := (Walk.support_map e w) ▸ hm
  obtain ⟨a,_,ha⟩ := List.mem_map.mp hs
  change a.val = f p at ha
  change i ∈ s (f p)
  rw [← ha]
  exact a.property

end BoundaryDomains.Bounds.Bag
