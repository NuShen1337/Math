import Statement.Foundations.GameCoding.DigitAssignment
import Theoretical.Foundations.EffectiveGraphs.EdgeRead

/-! # A base-m assignment records exactly a clique partition -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

theorem assignment_fin (T : Graph) (m : ℕ) (k : Fin (m^T.n)) :
    assignment T m k ↔
      Function.Surjective (finFunctionFinEquiv.symm k : Fin T.n → Fin m) ∧
      ∀ u v, u ≠ v → finFunctionFinEquiv.symm k u = finFunctionFinEquiv.symm k v →
        T.G.Adj u v := by
  constructor
  · rintro ⟨hs,he⟩
    constructor
    · intro x
      obtain ⟨i,hi,hc⟩ := hs x x.isLt
      exact ⟨⟨i,hi⟩,Fin.ext hc⟩
    · intro u v hn heq
      exact (Graph.at_fin u v).mp (he _ u.isLt _ v.isLt (fun e => hn (Fin.ext e))
        (congrArg Fin.val heq))
  · rintro ⟨hs,he⟩
    constructor
    · intro a ha
      obtain ⟨u,hu⟩ := hs ⟨a,ha⟩
      exact ⟨u,u.isLt,congrArg Fin.val hu⟩
    · intro i hi j hj hn hc
      let u : Fin T.n := ⟨i,hi⟩
      let v : Fin T.n := ⟨j,hj⟩
      exact (Graph.at_fin u v).mpr (he u v (fun e => hn (congrArg Fin.val e)) (Fin.ext hc))

theorem colour_search (T : Graph) (m : ℕ) :
    (∃ k < m^T.n, assignment T m k) ↔ HasPartition T.G m := by
  constructor
  · rintro ⟨k,hk,hc⟩
    exact ⟨_,(assignment_fin T m ⟨k,hk⟩).mp hc⟩
  · rintro ⟨c,hs,he⟩
    let k := finFunctionFinEquiv c
    refine ⟨k,k.isLt,(assignment_fin T m k).mpr ?_⟩
    simpa only [k,Equiv.symm_apply_apply] using And.intro hs he

end BoundaryDomains.Effective
