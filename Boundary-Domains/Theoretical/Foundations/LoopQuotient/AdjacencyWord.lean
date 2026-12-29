import Theoretical.Foundations.FiniteTestFormula.HeaderScan

/-! # An output bit for every ordered pair of vertex numbers -/

namespace BoundaryDomains.Bounded

open scoped Classical

open Effective
open FiniteTest hiding Test

theorem emit_adjacency {A : Type} {S : Frame A} (G : A → Graph)
    (b : A → ℕ → ℕ → Prop)
    (he : ∀ a (i j : Fin (G a).n), b a i.val j.val ↔ (G a).G.Adj i j)
    (hn : Quick S (fun a => (G a).n))
    (hb : Test (extend (extend S)) (fun x => b x.1.1 x.1.2 x.2)) :
    Emit S (fun a => graphCode (G a)) := by
  let entry := fun x : (A × ℕ) × ℕ => decide (b x.1.1 x.1.2 x.2)
  have hc : Test (extend (extend S)) (fun x => entry x) :=
    hb.ext (fun _ => by simp [entry])
  have row := Emit.bits (h := entry) hn.up hc
  apply ((emit_unit hn).append (Emit.blocks hn row)).ext
  intro a
  unfold graphCode blocks
  apply congrArg (List.append (unitCode (G a).n))
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp [entry, he a i j]

end BoundaryDomains.Bounded
