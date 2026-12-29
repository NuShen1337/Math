import Theoretical.Inverse.IndexedGraph.DecodeGraph
import Theoretical.Inverse.Specialize.PairProgram

/-! # Recovering the next input from a simulation record -/

namespace BoundaryDomains.Counter

open Effective

theorem restore_index :
    ∃ p : Cmd, ∀ s, ∃ t, Does (overwrite p) s t ∧ t 0=resume (s 0) ∧ t 1=s 1 := by
  have h : Run Zero resume := (Run.id.nsub (Run.const 1)).unpair.left.unpair.right.succ
  obtain ⟨p,hp⟩ := unary h.computable (by decide : 0<3)
  refine ⟨p,fun s => ?_⟩
  obtain ⟨u,hu,hk,he⟩ := hp s
  obtain ⟨t,ht,ha,hb⟩ := replace_first hu hk
  exact ⟨t,ht,ha.trans he,hb⟩

theorem delay_index {e i t : ℕ} (m : ℕ) (L : ℕ → Graph)
    (h : graphAt (Nat.pair (Nat.pair e i) t) = L i) :
    delay (fun k => (L k).n) i m ≤
      delay (fun k => (graphAt k).n) (Nat.pair (Nat.pair e i) t) m := by
  simp only [delay,h]
  gcongr
  exact (Nat.right_le_pair e i).trans (Nat.left_le_pair _ _)

end BoundaryDomains.Counter
