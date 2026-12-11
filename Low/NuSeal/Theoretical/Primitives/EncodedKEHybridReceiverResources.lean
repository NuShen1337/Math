import Theoretical.Primitives.EncodedKEHybridReceiverPrepare

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.EncodedKEHybridReceiver
open NandArithmetic GarblingCircuit
open scoped BigOperators

theorem hiddenCircuit_gates_le {a r k fg : Nat} (f : Bounded (1+r) k fg) (j i : Fin a) :
    (hiddenCircuit f j i).gates ≤ 3+fg := by
  by_cases h : i = j
  · simp [hiddenCircuit,h]
  · simp only [hiddenCircuit,h,↓reduceIte,firstCircuit_gates]
    exact Nat.add_le_add_left f.property 3

theorem imageBitCircuit_gates_le {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (j i : Fin a) (b : Bool) (t : Fin k) :
    (imageBitCircuit f j i b t).gates ≤ 14+2*fg := by
  have h := hiddenCircuit_gates_le f j i
  have hf := f.property
  cases b <;> simp only [imageBitCircuit,Bool.false_eq_true,↓reduceIte,
    Circuit.gates_comp,Circuit.gates_fanout,Circuit.gates_select,Circuit.gates_mapOutput,
    firstCircuit_gates,Circuit.gates_mux] <;> omega

theorem imagesCircuit_gates_le {a r k fg : Nat} (f : Bounded (1+r) k fg) (j : Fin a) :
    (imagesCircuit f j).gates ≤ (a*(2*k))*(14+2*fg) := by
  simp only [imagesCircuit,Circuit.gates_bundle]
  calc
    _ ≤ ∑ _ : Fin (a*(2*k)), (14+2*fg) := Finset.sum_le_sum (fun _ _ => imageBitCircuit_gates_le _ _ _ _ _)
    _ = _ := by simp [Nat.mul_comm]

theorem dataCircuit_gates_le {a r k fg : Nat} (f : Bounded (1+r) k fg) (j : Fin a) :
    (dataCircuit f j).gates ≤ 15+(a*(2*k))*(14+2*fg) := by
  have h := imagesCircuit_gates_le f j
  simp only [dataCircuit,Circuit.gates_fanout,constant_gates,Circuit.gates_select]
  omega

theorem descriptorCircuit_gates_le {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) (j : Fin a) :
    (descriptorCircuit f c j).gates ≤
      15+(a*(2*k))*(14+2*fg)+GCProgramSerialization.serializationBound a r k fg cg := by
  rw [descriptorCircuit,Circuit.gates_comp]
  exact Nat.add_le_add (dataCircuit_gates_le f j) (GCProgramSerialization.ordinaryGenerator_gates_le f c)

@[simp] theorem labelCircuit_gates {a r k : Nat} (i : Fin a) :
    (labelCircuit (r := r) (k := k) i).gates = 4 := by simp [labelCircuit]
@[simp] theorem labelsCircuit_gates (a r k : Nat) :
    (labelsCircuit a r k).gates = (a*(1+r))*4 := by simp [labelsCircuit]

def preparationBound (a r k fg cg : Nat) :=
  15+(a*(2*k))*(14+2*fg)+GCProgramSerialization.serializationBound a r k fg cg+(a*(1+r))*4

theorem prepareCircuit_gates_le {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) (j : Fin a) :
    (prepareCircuit f c j).gates ≤ preparationBound a r k fg cg := by
  simp only [prepareCircuit,Circuit.gates_fanout,labelsCircuit_gates,preparationBound]
  exact Nat.add_le_add_right (descriptorCircuit_gates_le f c j) _
end NuSeal.EncodedKEHybridReceiver
