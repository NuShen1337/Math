import Theoretical.Witness.WitnessBreakpointModel
import Theoretical.Machines.Core.ThresholdEncoding

namespace NPOracle.WitnessBreakpoint

open OracleDiagonal AdaptiveSATBlocks ThresholdEncoding

variable {q b cut : Nat}

theorem budget {br} (h : allowed q b cut br) : br.length ≤ q := by
  obtain ⟨x,z,_,rfl⟩ := h
  simpa [branch] using List.length_filter_le x (List.finRange q)

theorem local_bound {br} (h : allowed q b cut br) :
    ∀ test ∈ br, test.1.length ≤ 3*q+b := by
  obtain ⟨x,z,_,rfl⟩ := h
  intro test ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  simp [request,address]
  omega

def query (q b cut : Nat) : LayerQuery :=
  .nondet (allowed q b cut) q (3*q+b) (fun _ => budget) (fun _ => local_bound)

end NPOracle.WitnessBreakpoint
