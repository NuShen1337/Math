import Theoretical.Bounds.TreeOrder.PartialRows
import Paper.Bounds.TreeOrder.ExactTreeRank

/-! # The least height among all completions of the tested blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix SimpleGraph
open scoped Matrix
variable {α ι : Type} [Fintype α] {T : SimpleGraph α} {F : Coeff} {s : α → Finset ι}
  {A : Matrix ι ι ℂ} {E : ι → ι → Prop} {d h : ℕ}

theorem tested_minimum (meyer : MeyerDiagonal) (ht : T.IsTree)
    (hc : ∀ i, (T.induce {v | i ∈ s v}).Connected)
    (hE : ∀ i j, E i j → ∃ v, i ∈ s v ∧ j ∈ s v)
    (hn : (completionHeights F T s E A).Nonempty) :
    ∃ h d, IsLeast (completionHeights F T s E A) h ∧ IsLeast (testedRows F E A) d ∧
      h ≤ d ∧ d ≤ h + extra F := by
  let h := sInf (completionHeights F T s E A)
  have hh : IsLeast (completionHeights F T s E A) h :=
    ⟨Nat.sInf_mem hn,fun _ hm => Nat.sInf_le hm⟩
  obtain ⟨M,hf,hp,ha,he,hm⟩ := hh.1
  obtain ⟨b,hb,_,hu⟩ := finite_tree_gram meyer ht hc hf hp ha
  have hr := restrict_completion hE he hb.1
  let d := sInf (testedRows F E A)
  have hd : IsLeast (testedRows F E A) d :=
    ⟨Nat.sInf_mem ⟨b,hr⟩,fun _ hx => Nat.sInf_le hx⟩
  obtain ⟨x,hx,hxd⟩ := induced_completion T s hd.1
  exact ⟨h,d,hh,hd,(hh.2 hx).trans hxd,(hd.2 hr).trans (by rw [hm]; exact hu)⟩

theorem tested_continuous (hF : F = .real ∨ F = .complex) (ht : T.IsTree)
    (hc : ∀ i, (T.induce {v | i ∈ s v}).Connected)
    (hE : ∀ i j, E i j → ∃ v, i ∈ s v ∧ j ∈ s v)
    (hn : (completionHeights F T s E A).Nonempty) :
    ∃ h, IsLeast (completionHeights F T s E A) h ∧ IsLeast (testedRows F E A) h := by
  have hh : IsLeast (completionHeights F T s E A) (sInf (completionHeights F T s E A)) :=
    ⟨Nat.sInf_mem hn,fun _ hm => Nat.sInf_le hm⟩
  obtain ⟨M,hf,hp,ha,he,hm⟩ := hh.1
  refine ⟨_,hh,?_,?_⟩
  · rw [hm]
    exact restrict_completion hE he (exact_tree_rank hF ht hc hf hp ha).1
  intro d hd
  obtain ⟨x,hx,hxd⟩ := induced_completion T s hd
  exact (hh.2 hx).trans hxd

end BoundaryDomains.Bounds.Bag
