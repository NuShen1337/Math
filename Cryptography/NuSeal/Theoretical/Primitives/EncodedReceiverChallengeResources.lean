import Theoretical.Primitives.EncodedReceiverChallengeLaw
import Theoretical.Circuits.EncodedOracleDAGWiringTrace
import Theoretical.Circuits.NandMachineFamilyResources

/-! Actual site, gate, wire and every-path receiver costs of the whole wrapper. -/
noncomputable section
namespace NuSeal.EncodedReceiverChallenge
open EncodedOracleDAG KernelExecutionCore FiniteRealLaw
open WrapperResources NandMachineFamilyResources
open scoped BigOperators
variable {pubWidth length keyWidth : Nat} {ctxSig testSig : Signature}

@[simp] theorem firstSlot_constants (j i : Fin length) :
    (firstSlot pubWidth length keyWidth j i).program.constants = 2 := rfl
@[simp] theorem firstSlot_gates (j i : Fin length) :
    (firstSlot pubWidth length keyWidth j i).program.gates = 0 := rfl
@[simp] theorem firstSlot_calls (j i : Fin length) :
    (firstSlot pubWidth length keyWidth j i).program.calls = 1 := rfl
@[simp] theorem firstSlot_oracleCost (price : (receiverSignature keyWidth).Op → Nat) (j i : Fin length) :
    (firstSlot pubWidth length keyWidth j i).program.oracleCost price = price () := by
  simp [firstSlot,Program.oracleCost]

@[simp] theorem freshKeys_constants (j : Fin length) :
    (freshKeys pubWidth length keyWidth j).program.constants = 2*length := by simp [freshKeys,Nat.mul_comm]
@[simp] theorem freshKeys_gates (j : Fin length) :
    (freshKeys pubWidth length keyWidth j).program.gates = 0 := by simp [freshKeys]
@[simp] theorem freshKeys_calls (j : Fin length) :
    (freshKeys pubWidth length keyWidth j).program.calls = length := by simp [freshKeys]
@[simp] theorem freshKeys_oracleCost (price : (receiverSignature keyWidth).Op → Nat) (j : Fin length) :
    (freshKeys pubWidth length keyWidth j).program.oracleCost price = length*price () := by simp [freshKeys]

@[simp] theorem selectedBit_gates (j i : Fin length) (bit : Fin keyWidth) :
    (selectedBit pubWidth length keyWidth j i bit).gates = if i = j then 8 else 0 := by
  by_cases h : i=j <;> simp [selectedBit,h]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem selection_gates (j : Fin length) :
    (selection pubWidth length keyWidth j).gates = 8*keyWidth := by
  simp only [selection,NandArithmetic.Circuit.gates_fanout,NandArithmetic.Circuit.gates_select,
    Nat.zero_add,selectedKeys,NandArithmetic.Circuit.gates_bundle,selectedBit_gates]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp [Nat.mul_comm]
  · intro b hb hbj
    simp [hbj]
  · simp

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem generate_constants (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length) :
    (generate pubWidth length keyWidth C j).program.constants = C.program.constants+2*length := by
  simp [generate,withContext,Circuit.keepInput,Circuit.ofNand]
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem generate_gates (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length) :
    (generate pubWidth length keyWidth C j).program.gates = C.program.gates+8*keyWidth := by
  simp [generate,withContext,Circuit.keepInput,Circuit.ofNand]
  exact selection_gates j
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem generate_calls (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length) :
    (generate pubWidth length keyWidth C j).program.calls = C.program.calls+length := by
  simp [generate,withContext,Circuit.keepInput,Circuit.ofNand]
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem generate_oracleCost
    (price : (sumSignature ctxSig (receiverSignature keyWidth)).Op → Nat)
    (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length) :
    (generate pubWidth length keyWidth C j).program.oracleCost price =
      C.program.oracleCost (price ∘ Sum.inl)+length*price (.inr ()) := by
  simp [generate,withContext,Circuit.keepInput,Circuit.ofNand]

@[simp] theorem circuit_constants (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length)
    (T : Circuit testSig (pubWidth+length*keyWidth) 1) :
    (circuit pubWidth length keyWidth C j T).program.constants =
      (C.program.constants+2*length)+T.program.constants := by simp [circuit]
@[simp] theorem circuit_gates (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length)
    (T : Circuit testSig (pubWidth+length*keyWidth) 1) :
    (circuit pubWidth length keyWidth C j T).program.gates =
      (C.program.gates+8*keyWidth)+T.program.gates := by simp [circuit]
@[simp] theorem circuit_calls (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length)
    (T : Circuit testSig (pubWidth+length*keyWidth) 1) :
    (circuit pubWidth length keyWidth C j T).program.calls =
      (C.program.calls+length)+T.program.calls := by simp [circuit]
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem circuit_oracleCost
    (price : (sumSignature (sumSignature ctxSig (receiverSignature keyWidth)) testSig).Op → Nat)
    (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length)
    (T : Circuit testSig (pubWidth+length*keyWidth) 1) :
    (circuit pubWidth length keyWidth C j T).program.oracleCost price =
      (C.program.oracleCost (price ∘ Sum.inl ∘ Sum.inl)+length*price (.inl (.inr ())))+
        T.program.oracleCost (price ∘ Sum.inr) := by
  simp [circuit,Function.comp_def]

private theorem outputArity_cost {σ : Signature} {n w : Nat} (p : Program σ n w) :
    p.oracleWires = p.oracleCost σ.outputArity := by
  induction p <;> simp_all [Program.oracleWires,Program.oracleCost]

theorem circuit_oracleWires (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length)
    (T : Circuit testSig (pubWidth+length*keyWidth) 1) :
    (circuit pubWidth length keyWidth C j T).program.oracleWires =
      (C.program.oracleWires+length*keyWidth)+T.program.oracleWires := by
  rw [outputArity_cost,circuit_oracleCost,outputArity_cost,outputArity_cost]
  rfl

attribute [local irreducible] circuit generate withContext freshKeys selection selectedKeys

theorem circuit_wires (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length)
    (T : Circuit testSig (pubWidth+length*keyWidth) 1) :
    (circuit pubWidth length keyWidth C j T).wires =
      keyWidth+((C.program.constants+2*length)+T.program.constants)+
        ((C.program.gates+8*keyWidth)+T.program.gates)+
          ((C.program.oracleWires+length*keyWidth)+T.program.oracleWires) := by
  have h := (circuit pubWidth length keyWidth C j T).program.wire_count
  rw [circuit_constants,circuit_gates,circuit_oracleWires] at h
  exact h

/-- A physical-site upper bound valid for every path, including zero-weight outcomes. -/
theorem circuit_traceCost_le
    (sem : Semantics (sumSignature (sumSignature ctxSig (receiverSignature keyWidth)) testSig))
    (price : (sumSignature (sumSignature ctxSig (receiverSignature keyWidth)) testSig).Op → Nat)
    (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length)
    (T : Circuit testSig (pubWidth+length*keyWidth) 1) (challenge : Bits keyWidth)
    (path : ((circuit pubWidth length keyWidth C j T).execute sem challenge).Space) :
    traceCost (fun e : Event _ => price e.1)
      (((circuit pubWidth length keyWidth C j T).execute sem challenge).events path) ≤
      (C.program.oracleCost (price ∘ Sum.inl ∘ Sum.inl)+length*price (.inl (.inr ())))+
        T.program.oracleCost (price ∘ Sum.inr) := by
  have h := (circuit pubWidth length keyWidth C j T).program.execute_traceCost_le sem price challenge path
  rw [circuit_oracleCost] at h
  exact h

end NuSeal.EncodedReceiverChallenge
