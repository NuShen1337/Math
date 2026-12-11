import Theoretical.Primitives.QuantumOracleBackendPrimitives
import Theoretical.Transfer.Quantum.QuantumOracleBackendTensor

/-!
# Whole-program relocation onto a disjoint quantum bank

Every instruction is relocated by finite wire embeddings. Tensor framing is
proved for the entire measurement path, including classical feed-forward and
zero-probability branches. This is a semantic compiler lemma, not a supplied
simulation certificate or an assumption that arbitrary maps are efficient.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG

def Guard.relabel {c C : Nat} (wire : Fin c ↪ Fin C) : Guard c → Guard C
  | .always => .always
  | .bit i => .bit (wire i)

def Operation.relabel {c C q Q : Nat} (classicalWire : Fin c ↪ Fin C)
    (quantumWire : Fin (q + 1) ↪ Fin (Q + 1)) : Operation c q → Operation C Q
  | .gate g => .gate (g.relabel quantumWire)
  | .measure i dst => .measure (quantumWire i) (classicalWire dst)
  | .nand l r dst => .nand (classicalWire l) (classicalWire r) (classicalWire dst)
  | .set dst b => .set (classicalWire dst) b

def Instruction.relabel {c C q Q : Nat} (classicalWire : Fin c ↪ Fin C)
    (quantumWire : Fin (q + 1) ↪ Fin (Q + 1)) (i : Instruction c q) : Instruction C Q :=
  ⟨i.guard.relabel classicalWire, i.operation.relabel classicalWire quantumWire⟩

def Code.relabel {c C q Q : Nat} (classicalWire : Fin c ↪ Fin C)
    (quantumWire : Fin (q + 1) ↪ Fin (Q + 1)) : Code c q → Code C Q
  | .nil => .nil
  | .cons i p => .cons (i.relabel classicalWire quantumWire)
      (p.relabel classicalWire quantumWire)

@[simp] theorem Code.length_relabel {c C q Q : Nat} (cw : Fin c ↪ Fin C)
    (qw : Fin (q + 1) ↪ Fin (Q + 1)) (p : Code c q) :
    (p.relabel cw qw).length = p.length := by
  induction p <;> simp_all [relabel, length]

def Code.traceRelabelEquiv {c C q Q : Nat} (cw : Fin c ↪ Fin C)
    (qw : Fin (q + 1) ↪ Fin (Q + 1)) :
    (p : Code c q) → p.Trace ≃ (p.relabel cw qw).Trace
  | .nil => Equiv.refl Unit
  | .cons _ p => (Equiv.refl Bool).prodCongr (p.traceRelabelEquiv cw qw)

/-- Only the chosen classical wires are read; quantum workspace is tensor-framed. -/
def Framed {c C q Q : Nat} {R : Type} (cw : Fin c ↪ Fin C) (f : Frame q Q R)
    (φ : R → ℂ) (small : Configuration c q) (large : Configuration C Q) : Prop :=
  (∀ i, large.classical (cw i) = small.classical i) ∧ large.quantum = f.tensor small.quantum φ

theorem restrict_update {c C : Nat} (cw : Fin c ↪ Fin C) (s : Bits c) (S : Bits C)
    (h : ∀ i, S (cw i) = s i) (dst : Fin c) (value : Bool) (i : Fin c) :
    Function.update S (cw dst) value (cw i) = Function.update s dst value i := by
  by_cases hi : i = dst
  · subst i; simp
  · have he : cw i ≠ cw dst := fun he => hi (cw.injective he)
    simp [Function.update, hi, he, h]

theorem Guard.eval_relabel {c C : Nat} (cw : Fin c ↪ Fin C)
    (s : Bits c) (S : Bits C) (h : ∀ i, S (cw i) = s i) (g : Guard c) :
    (g.relabel cw).eval S = g.eval s := by
  cases g <;> simp [relabel, eval, h]

theorem Framed.deterministicBranch {c C q Q : Nat} {R : Type}
    {cw : Fin c ↪ Fin C} {f : Frame q Q R} {φ : R → ℂ}
    {s : Configuration c q} {S : Configuration C Q} (h : Framed cw f φ s S)
    (result : Bool) : Framed cw f φ (deterministicBranch s result)
      (deterministicBranch S result) := by
  cases result
  · exact h
  · constructor
    · exact h.1
    · funext b
      change (0 : ℂ) = 0 * φ (f.split b).2
      simp

theorem Operation.branch_relabel {c C q Q : Nat} {R : Type}
    (cw : Fin c ↪ Fin C) (f : Frame q Q R) (φ : R → ℂ)
    (op : Operation c q) (s : Configuration c q) (S : Configuration C Q)
    (h : Framed cw f φ s S) (result : Bool) :
    Framed cw f φ (op.branch s result)
      ((op.relabel cw f.wire).branch S result) := by
  cases op with
  | gate g =>
      apply Framed.deterministicBranch
      exact ⟨h.1, by simpa only [h.2] using f.relabel_gate_tensor g s.quantum φ⟩
  | measure i dst =>
      constructor
      · exact restrict_update cw s.classical S.classical h.1 dst result
      · simpa only [relabel, branch, h.2] using f.project_tensor i result s.quantum φ
  | nand l r dst =>
      apply Framed.deterministicBranch
      constructor
      · simpa only [h.1] using restrict_update cw s.classical S.classical h.1 dst
          (!(s.classical l && s.classical r))
      · exact h.2
  | set dst b =>
      apply Framed.deterministicBranch
      exact ⟨restrict_update cw s.classical S.classical h.1 dst b, h.2⟩

theorem Instruction.branch_relabel {c C q Q : Nat} {R : Type}
    (cw : Fin c ↪ Fin C) (f : Frame q Q R) (φ : R → ℂ)
    (i : Instruction c q) (s : Configuration c q) (S : Configuration C Q)
    (h : Framed cw f φ s S) (result : Bool) :
    Framed cw f φ (i.branch s result)
      ((i.relabel cw f.wire).branch S result) := by
  have hg := i.guard.eval_relabel cw s.classical S.classical h.1
  simp only [relabel, branch, hg]
  cases he : i.guard.eval s.classical
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h.deterministicBranch result
  · simp only [↓reduceIte]
    exact i.operation.branch_relabel cw f φ s S h result

theorem Code.run_relabel {c C q Q : Nat} {R : Type}
    (cw : Fin c ↪ Fin C) (f : Frame q Q R) (φ : R → ℂ)
    (p : Code c q) (s : Configuration c q) (S : Configuration C Q)
    (h : Framed cw f φ s S) (path : p.Trace) :
    Framed cw f φ (p.run s path)
      ((p.relabel cw f.wire).run S (p.traceRelabelEquiv cw f.wire path)) := by
  induction p generalizing s S with
  | nil => exact h
  | cons i p ih =>
      exact ih (i.branch s path.1) ((i.relabel cw f.wire).branch S path.1)
        (i.branch_relabel cw f φ s S h path.1) path.2

theorem Code.relocated_branch_mass {c C q Q : Nat} {R : Type} [Fintype R]
    (cw : Fin c ↪ Fin C) (f : Frame q Q R) (φ : R → ℂ)
    (p : Code c q) (s : Configuration c q) (S : Configuration C Q)
    (h : Framed cw f φ s S) (path : p.Trace) :
    mass ((p.relabel cw f.wire).run S (p.traceRelabelEquiv cw f.wire path)).quantum =
      mass (p.run s path).quantum * ∑ r, Complex.normSq (φ r) := by
  rw [(p.run_relabel cw f φ s S h path).2]
  exact f.mass_tensor _ φ

@[simp] theorem deterministicBranch_classical {c q : Nat} (s : Configuration c q)
    (result : Bool) : (deterministicBranch s result).classical = s.classical := by
  cases result <;> rfl

theorem Operation.relabel_outside {c C q Q : Nat} (cw : Fin c ↪ Fin C)
    (qw : Fin (q + 1) ↪ Fin (Q + 1)) (op : Operation c q)
    (S : Configuration C Q) (result : Bool) (j : Fin C)
    (outside : ∀ i, j ≠ cw i) :
    ((op.relabel cw qw).branch S result).classical j = S.classical j := by
  cases op <;> simp [relabel, branch, deterministicBranch_classical, outside,
    Function.update_of_ne]

theorem Instruction.relabel_outside {c C q Q : Nat} (cw : Fin c ↪ Fin C)
    (qw : Fin (q + 1) ↪ Fin (Q + 1)) (i : Instruction c q)
    (S : Configuration C Q) (result : Bool) (j : Fin C)
    (outside : ∀ k, j ≠ cw k) :
    ((i.relabel cw qw).branch S result).classical j = S.classical j := by
  unfold branch
  split
  · exact i.operation.relabel_outside cw qw S result j outside
  · exact congrFun (deterministicBranch_classical S result) j

theorem Code.relabel_outside {c C q Q : Nat} (cw : Fin c ↪ Fin C)
    (qw : Fin (q + 1) ↪ Fin (Q + 1)) (p : Code c q)
    (S : Configuration C Q) (path : p.Trace) (j : Fin C)
    (outside : ∀ i, j ≠ cw i) :
    ((p.relabel cw qw).run S (p.traceRelabelEquiv cw qw path)).classical j =
      S.classical j := by
  induction p generalizing S with
  | nil => rfl
  | cons i p ih =>
      exact (ih ((i.relabel cw qw).branch S path.1) path.2).trans
        (i.relabel_outside cw qw S path.1 j outside)

end NuSeal.QuantumOracleBackend
