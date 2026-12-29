import Statement.Inverse.EffectiveCubic.PathNumbering
import Theoretical.Inverse.Threads.ThreadGirth
import Theoretical.Inverse.Threads.ThreadDegree

/-! # Any explicit numbering of the paths gives the same degree and girth bounds -/

namespace BoundaryDomains.CodeGraph

open Cubic SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {r : ℕ}

theorem path_bounds (e : V ≃ Fin (Fintype.card V)) (G : SimpleGraph V) (hr : 0 < r) :
    (∀ x, (thread G (pathSlot e r)).degree x ≤ 3) ∧
      (r:ℕ∞) ≤ (thread G (pathSlot e r)).egirth := by
  let k := e.trans (Fintype.equivFin V).symm
  have he (v : V) : pathSlot e r v = place r (k v) := by
    apply Fin.ext
    simp [pathSlot,k,place]
  let J := SimpleGraph.comap k.symm G
  have h : thread G (pathSlot e r) ≃g thread J (place r) := by
    refine ⟨Equiv.prodCongr k (Equiv.refl _),?_⟩
    rintro ⟨a,i⟩ ⟨b,j⟩
    change ((k a = k b ∧ (chain _).Adj i j) ∨
      G.Adj (k.symm (k a)) (k.symm (k b)) ∧
        i = evenSite (place r (k b)) ∧ j = evenSite (place r (k a))) ↔
      ((a = b ∧ (chain _).Adj i j) ∨ G.Adj a b ∧
        i = evenSite (pathSlot e r b) ∧ j = evenSite (pathSlot e r a))
    rw [k.injective.eq_iff,Equiv.symm_apply_apply,Equiv.symm_apply_apply,he,he]
  exact ⟨fun x => (h.degree_eq x).symm.le.trans (thread_degree J hr _),
    h.egirth_eq.symm ▸ thread_wide r J⟩

end BoundaryDomains.CodeGraph
