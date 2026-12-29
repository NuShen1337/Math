import Theoretical.Inverse.IndexedGraph.BoundedGraph
import Theoretical.Inverse.Specialize.PairProgram

/-! # A fixed counter program that returns an input and its first successful time -/

namespace BoundaryDomains.Counter

open Effective List.Vector

theorem graph_execution :
    ∃ p : Cmd, ∀ s : File, ∀ y ∈ execute (s 0),
      ∃ (m : ℕ) (t : File), Does p s t ∧ t 0=Nat.pair (s 0) m ∧ t 1=s 1 ∧
        finiteRun (s 0) m=some y := by
  let a : Fin 1 → ℕ := fun _ => 0
  have ha : Below a 2 := fun _ => by decide
  obtain ⟨p,hp⟩ := of_primrec stop_test _ _ (below_extend ha)
  obtain ⟨q,hq⟩ := binary (g:=fun z => Nat.pair z.1 z.2)
    (Primrec₂.natPair.to_comp.comp .fst .snd) (by decide : 0<3) (by decide : 2<3)
  refine ⟨.seq (.seq (clear 2) (.seq p (.loop 3 (.seq (bump 2) p)))) (overwrite q),?_⟩
  intro s y hy
  obtain ⟨m,hm,he⟩ := first_stop hy
  have hx : Loaded a s (s 0 ::ᵥ nil) := by
    intro i
    rw [Subsingleton.elim i 0,get_cons_zero]
  obtain ⟨u,hu,hk,hm'⟩ := search_time ha hx hp hm
  obtain ⟨v,hv,hk',hv'⟩ := hq u
  obtain ⟨t,ht,h₀,h₁⟩ := replace_first hv hk'
  refine ⟨m,t,hu.seq ht,h₀.trans ?_,h₁.trans (hk 1 (by decide)),he⟩
  exact hv'.trans (congrArg₂ Nat.pair (hk 0 (by decide)) hm')

end BoundaryDomains.Counter
