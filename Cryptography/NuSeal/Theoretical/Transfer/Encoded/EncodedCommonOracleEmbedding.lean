import Theoretical.Circuits.EncodedOracleDAGTrace

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! New reconstruction: disjoint finite signatures retain all bit arities.
Embedding adds no operation, wire, gate, or semantic assumption. -/
namespace NuSeal.EncodedOracleDAG
open FiniteRealLaw

def sumSignature (σ τ : Signature) : Signature where
  Op := σ.Op ⊕ τ.Op
  finite := inferInstance
  inputArity := Sum.elim σ.inputArity τ.inputArity
  outputArity := Sum.elim σ.outputArity τ.outputArity

def leftSemantics {σ τ : Signature} (sem : Semantics (sumSignature σ τ)) : Semantics σ :=
  fun op => sem (Sum.inl op)
def rightSemantics {σ τ : Signature} (sem : Semantics (sumSignature σ τ)) : Semantics τ :=
  fun op => sem (Sum.inr op)
def sumSemantics {σ τ : Signature} (a : Semantics σ) (b : Semantics τ) :
    Semantics (sumSignature σ τ) := fun op => match op with
  | .inl op => a op
  | .inr op => b op
@[simp] theorem leftSemantics_sum {σ τ : Signature} (a : Semantics σ) (b : Semantics τ) :
    leftSemantics (sumSemantics a b) = a := rfl
@[simp] theorem rightSemantics_sum {σ τ : Signature} (a : Semantics σ) (b : Semantics τ) :
    rightSemantics (sumSemantics a b) = b := rfl

namespace Program
variable {σ τ : Signature} {n w : Nat}

def inl (τ : Signature) {n w : Nat} (p : Program σ n w) :
    Program (sumSignature σ τ) n w := match p with
  | .inputs _ => .inputs n
  | .const p b => .const (p.inl τ) b
  | .nand p i j => .nand (p.inl τ) i j
  | .oracle p op args enable => .oracle (p.inl τ) (Sum.inl op) args enable

@[simp] theorem eval_inl (sem : Semantics (sumSignature σ τ))
    (p : Program σ n w) (x : Bits n) :
    (p.inl τ).eval sem x = p.eval (leftSemantics sem) x := by
  induction p with
  | inputs => rfl
  | const p b ih => simp only [inl,eval,ih]
  | nand p i j ih => simp only [inl,eval,ih]
  | oracle p op args enable ih => simp only [inl,eval,ih,leftSemantics]; rfl

@[simp] theorem valid_inl (price : (sumSignature σ τ).Op → Nat)
    (p : Program σ n w) (x : Bits n) (post : Bits w → Nat → Prop) :
    (p.inl τ).Valid price x post ↔ p.Valid (price ∘ Sum.inl) x post := by
  induction p with
  | inputs => rfl
  | const p b ih => exact ih _
  | nand p i j ih => exact ih _
  | oracle p op args enable ih => exact ih _

@[simp] theorem constants_inl (p : Program σ n w) :
    (p.inl τ).constants = p.constants := by
  induction p <;> simp_all [inl,constants]

@[simp] theorem gates_inl (p : Program σ n w) :
    (p.inl τ).gates = p.gates := by
  induction p <;> simp_all [inl,gates]

@[simp] theorem calls_inl (p : Program σ n w) :
    (p.inl τ).calls = p.calls := by
  induction p <;> simp_all [inl,calls]

@[simp] theorem oracleCost_inl (price : (sumSignature σ τ).Op → Nat) (p : Program σ n w) :
    (p.inl τ).oracleCost price = p.oracleCost (price ∘ Sum.inl) := by
  induction p <;> simp_all [inl,oracleCost,Function.comp_def]

def inr (σ : Signature) {n w : Nat} (p : Program τ n w) :
    Program (sumSignature σ τ) n w := match p with
  | .inputs _ => .inputs n
  | .const p b => .const (p.inr σ) b
  | .nand p i j => .nand (p.inr σ) i j
  | .oracle p op args enable => .oracle (p.inr σ) (Sum.inr op) args enable

@[simp] theorem eval_inr (sem : Semantics (sumSignature σ τ))
    (p : Program τ n w) (x : Bits n) :
    (p.inr σ).eval sem x = p.eval (rightSemantics sem) x := by
  induction p with
  | inputs => rfl
  | const p b ih => simp only [inr,eval,ih]
  | nand p i j ih => simp only [inr,eval,ih]
  | oracle p op args enable ih => simp only [inr,eval,ih,rightSemantics]; rfl

@[simp] theorem valid_inr (price : (sumSignature σ τ).Op → Nat)
    (p : Program τ n w) (x : Bits n) (post : Bits w → Nat → Prop) :
    (p.inr σ).Valid price x post ↔ p.Valid (price ∘ Sum.inr) x post := by
  induction p with
  | inputs => rfl
  | const p b ih => exact ih _
  | nand p i j ih => exact ih _
  | oracle p op args enable ih => exact ih _

@[simp] theorem constants_inr (p : Program τ n w) :
    (p.inr σ).constants = p.constants := by
  induction p <;> simp_all [inr,constants]

@[simp] theorem gates_inr (p : Program τ n w) :
    (p.inr σ).gates = p.gates := by
  induction p <;> simp_all [inr,gates]

@[simp] theorem calls_inr (p : Program τ n w) :
    (p.inr σ).calls = p.calls := by
  induction p <;> simp_all [inr,calls]

@[simp] theorem oracleCost_inr (price : (sumSignature σ τ).Op → Nat) (p : Program τ n w) :
    (p.inr σ).oracleCost price = p.oracleCost (price ∘ Sum.inr) := by
  induction p <;> simp_all [inr,oracleCost,Function.comp_def]

end Program
namespace Circuit
variable {σ τ : Signature} {n w : Nat}

def inl (τ : Signature) (c : Circuit σ n w) : Circuit (sumSignature σ τ) n w :=
  ⟨c.wires,c.program.inl τ,c.output⟩
@[simp] theorem eval_inl (sem : Semantics (sumSignature σ τ)) (c : Circuit σ n w) (x : Bits n) :
    (c.inl τ).eval sem x = c.eval (leftSemantics sem) x := by
  simp only [inl,eval,Program.eval_inl]
@[simp] theorem valid_inl (price : (sumSignature σ τ).Op → Nat)
    (c : Circuit σ n w) (x : Bits n) (post : Bits w → Nat → Prop) :
    (c.inl τ).Valid price x post ↔ c.Valid (price ∘ Sum.inl) x post :=
  Program.valid_inl price c.program x _

@[simp] theorem constants_inl (c : Circuit σ n w) :
    (c.inl τ).program.constants = c.program.constants := Program.constants_inl c.program

@[simp] theorem gates_inl (c : Circuit σ n w) :
    (c.inl τ).program.gates = c.program.gates := Program.gates_inl c.program

@[simp] theorem calls_inl (c : Circuit σ n w) :
    (c.inl τ).program.calls = c.program.calls := Program.calls_inl c.program

@[simp] theorem oracleCost_inl (price : (sumSignature σ τ).Op → Nat) (c : Circuit σ n w) :
    (c.inl τ).program.oracleCost price = c.program.oracleCost (price ∘ Sum.inl) :=
  Program.oracleCost_inl price c.program

def inr (σ : Signature) (c : Circuit τ n w) : Circuit (sumSignature σ τ) n w :=
  ⟨c.wires,c.program.inr σ,c.output⟩
@[simp] theorem eval_inr (sem : Semantics (sumSignature σ τ)) (c : Circuit τ n w) (x : Bits n) :
    (c.inr σ).eval sem x = c.eval (rightSemantics sem) x := by
  simp only [inr,eval,Program.eval_inr]
@[simp] theorem valid_inr (price : (sumSignature σ τ).Op → Nat)
    (c : Circuit τ n w) (x : Bits n) (post : Bits w → Nat → Prop) :
    (c.inr σ).Valid price x post ↔ c.Valid (price ∘ Sum.inr) x post :=
  Program.valid_inr price c.program x _

@[simp] theorem constants_inr (c : Circuit τ n w) :
    (c.inr σ).program.constants = c.program.constants := Program.constants_inr c.program

@[simp] theorem gates_inr (c : Circuit τ n w) :
    (c.inr σ).program.gates = c.program.gates := Program.gates_inr c.program

@[simp] theorem calls_inr (c : Circuit τ n w) :
    (c.inr σ).program.calls = c.program.calls := Program.calls_inr c.program

@[simp] theorem oracleCost_inr (price : (sumSignature σ τ).Op → Nat) (c : Circuit τ n w) :
    (c.inr σ).program.oracleCost price = c.program.oracleCost (price ∘ Sum.inr) :=
  Program.oracleCost_inr price c.program

end Circuit
end NuSeal.EncodedOracleDAG
