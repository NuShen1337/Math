import Statement.Inverse.IndexedGraph.GraphExecution
import Theoretical.Foundations.Oracle.FiniteSimulation

/-! # A universal graph numbering and its bounded decoder -/

namespace BoundaryDomains.Counter

open Effective Nat.Partrec Denumerable Encodable

theorem graph_code {L : ℕ → Graph} (hl : Run Zero L) : ∃ e, Prints e L := by
  obtain ⟨f,hf,he⟩ := hl
  have ht : Computable (fun n : ℕ => f n.unpair.2) :=
    hf.computable.comp (Primrec.snd.comp Primrec.unpair).to_comp
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp ht)
  refine ⟨encode c, fun i => ⟨f i,?_,he i⟩⟩
  rw [execute,Nat.unpair_pair,ofNat_encode,hc]
  simp

theorem graphAt_run : Run Zero graphAt := by
  have h : Run Zero Nat.unpair := Run.id.unpair
  have hx := (simulation h.left h.right).nsub (.const 1)
  apply (Run.decode.comp hx).ext
  intro i
  unfold graphAt
  cases finiteRun i.unpair.1 i.unpair.2 <;> simp

theorem graphAt_value {z t y : ℕ} (h : finiteRun z t = some y) :
    graphAt (Nat.pair z t) = read y := by
  simp [graphAt,h]

end BoundaryDomains.Counter
