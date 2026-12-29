import Statement.Inverse.IndexedGraph.GraphExecution
import Theoretical.Foundations.Oracle.FiniteSimulation
import Theoretical.Inverse.PrimitiveCompiler.UnaryBinary

/-! # Searching the fuel bound for a graph code -/

namespace BoundaryDomains.Counter

open Effective Denumerable Nat.Partrec List.Vector

theorem stop_test : Primrec pending := by
  have h : Primrec (fun v : Args 2 => finiteRun v.tail.head v.head) := by
    have hr : Primrec (fun v : Args 2 => v.tail.head) :=
      Primrec.vector_head.comp Primrec.vector_tail
    exact Code.primrec_evaln.comp
      ((Primrec.vector_head.pair ((Primrec.ofNat Code).comp
        (Primrec.fst.comp (Primrec.unpair.comp hr)))).pair hr)
  apply (Primrec.cond (Primrec.option_isSome.comp h) (Primrec.const 0) (Primrec.const 1)).of_eq
  intro v
  cases hv : (finiteRun v.tail.head v.head).isSome <;> simp [pending,hv]

theorem first_stop {z y : ℕ} (hy : y ∈ execute z) :
    ∃ m : ℕ, (∀ j ≤ m, pending (j ::ᵥ z ::ᵥ nil)=0 ↔ j=m) ∧ finiteRun z m=some y := by
  classical
  have h : ∃ t, seen z t := halt_seen hy.fst
  let m := Nat.find h
  obtain ⟨w,hw⟩ := seen_iff.mp (Nat.find_spec h)
  have hw' : w ∈ execute z := Code.evaln_sound hw
  have he : w=y := Part.mem_unique hw' hy
  subst w
  refine ⟨m,fun j hj => ?_,hw⟩
  rcases hj.eq_or_lt with rfl|hlt
  · simp [pending,m,hw]
  have hn : ¬ seen z j := Nat.find_min h hlt
  unfold seen at hn
  simp [pending,hn,hlt.ne]

end BoundaryDomains.Counter
