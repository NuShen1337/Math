import Theoretical.Transfer.Quantum.QuantumOracleBackendGates

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Tensor frames for disjoint-register quantum instruction relocation

The split acts on computational-basis indices, not on quantum states. A tensor
state is represented by the product of amplitudes. This does not copy, measure
or turn either quantum factor into a classical wire value. The frame laws are
ordinary finite-wire facts needed by the subsequent compiler relocation proof.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG
open scoped BigOperators

/-- A finite bank of addressed qubits and the complementary basis index. -/
structure Frame (localQ ambientQ : Nat) (Rest : Type) where
  wire : Fin (localQ + 1) ↪ Fin (ambientQ + 1)
  split : Register ambientQ ≃ Register localQ × Rest
  bit : ∀ b i, (split b).1 i = b (wire i)
  update : ∀ b i value, split (Function.update b (wire i) value) =
    (Function.update (split b).1 i value, (split b).2)

def Frame.tensor {l a : Nat} {R : Type} (f : Frame l a R)
    (ψ : Amplitude l) (φ : R → ℂ) : Amplitude a :=
  fun b => ψ (f.split b).1 * φ (f.split b).2

theorem Frame.mass_tensor {l a : Nat} {R : Type} [Fintype R]
    (f : Frame l a R) (ψ : Amplitude l) (φ : R → ℂ) :
    mass (f.tensor ψ φ) = mass ψ * ∑ r, Complex.normSq (φ r) := by
  unfold mass
  calc
    _ = ∑ z : Register l × R, Complex.normSq (ψ z.1 * φ z.2) :=
      (Equiv.sum_comp f.split (fun z => Complex.normSq (ψ z.1 * φ z.2)))
    _ = _ := by
      simp only [Fintype.sum_prod_type, Complex.normSq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]

def Gate.relabel {l a : Nat} (wire : Fin (l + 1) ↪ Fin (a + 1)) : Gate l → Gate a
  | .x i => .x (wire i)
  | .h i => .h (wire i)
  | .t i => .t (wire i)
  | .cnot control target hne => .cnot (wire control) (wire target)
      (fun he => hne (wire.injective he))

theorem Frame.split_flip {l a : Nat} {R : Type} (f : Frame l a R)
    (i : Fin (l + 1)) (b : Register a) :
    f.split (flip (f.wire i) b) = (flip i (f.split b).1, (f.split b).2) := by
  simp only [flip, f.update, f.bit]

theorem Frame.relabel_gate_tensor {l a : Nat} {R : Type} (f : Frame l a R)
    (g : Gate l) (ψ : Amplitude l) (φ : R → ℂ) :
    (g.relabel f.wire).apply (f.tensor ψ φ) = f.tensor (g.apply ψ) φ := by
  funext b
  cases g with
  | x i => simp [Gate.relabel, Gate.apply, tensor, f.split_flip]
  | h i =>
      simp only [Gate.relabel, Gate.apply, hadamard, Fin.insertNth_removeNth,
        tensor, f.update, ← f.bit]
      cases h : (f.split b).1 i <;> simp [] <;> ring
  | t i =>
      simp only [Gate.relabel, Gate.apply, phase, tensor, ← f.bit]
      cases h : (f.split b).1 i <;> simp [mul_assoc]
  | cnot control target h =>
      simp only [Gate.relabel, Gate.apply, controlledFlip, tensor, ← f.bit]
      cases hb : (f.split b).1 control <;> simp [f.split_flip]

theorem Frame.project_tensor {l a : Nat} {R : Type} (f : Frame l a R)
    (i : Fin (l + 1)) (result : Bool) (ψ : Amplitude l) (φ : R → ℂ) :
    project (f.wire i) result (f.tensor ψ φ) = f.tensor (project i result ψ) φ := by
  funext b
  simp only [project, tensor, ← f.bit]
  split <;> simp_all

/-- The two-bank concatenation on basis indices. -/
def registerAppendEquiv (l r : Nat) :
    (Register l × Register r) ≃ Bits ((l + 1) + (r + 1)) where
  toFun b := Fin.append b.1 b.2
  invFun b := (fun i => b (i.castAdd (r + 1)), fun i => b (i.natAdd (l + 1)))
  left_inv b := by simp
  right_inv b := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- The ambient extra-qubit count for two nonempty banks. -/
def joinQ (l r : Nat) : Nat := l + r + 1

def joinWireEquiv (l r : Nat) : Fin ((l + 1) + (r + 1)) ≃ Fin (joinQ l r + 1) :=
  finCongr (by unfold joinQ; omega)

def leftBankWire (l r : Nat) : Fin (l + 1) ↪ Fin (joinQ l r + 1) where
  toFun i := joinWireEquiv l r (i.castAdd (r + 1))
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun k : Fin ((l + 1) + (r + 1)) => k.val)
      ((joinWireEquiv l r).injective h)

def rightBankWire (l r : Nat) : Fin (r + 1) ↪ Fin (joinQ l r + 1) where
  toFun i := joinWireEquiv l r (i.natAdd (l + 1))
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val ((joinWireEquiv l r).injective h)
    change l + 1 + i.val = l + 1 + j.val at hv
    omega

def joinedRegisters (l r : Nat) : (Register l × Register r) ≃ Register (joinQ l r) :=
  (registerAppendEquiv l r).trans
    ((joinWireEquiv l r).arrowCongr (Equiv.refl Bool))

@[simp] theorem joinedRegisters_left (l r : Nat) (b : Register l × Register r)
    (i : Fin (l + 1)) : joinedRegisters l r b (leftBankWire l r i) = b.1 i := by
  simp [joinedRegisters, Equiv.arrowCongr, leftBankWire, registerAppendEquiv]

@[simp] theorem joinedRegisters_right (l r : Nat) (b : Register l × Register r)
    (i : Fin (r + 1)) : joinedRegisters l r b (rightBankWire l r i) = b.2 i := by
  simp [joinedRegisters, Equiv.arrowCongr, rightBankWire, registerAppendEquiv]

theorem split_joined_left (l r : Nat) (b : Register (joinQ l r))
    (i : Fin (l + 1)) : ((joinedRegisters l r).symm b).1 i = b (leftBankWire l r i) := by
  simpa only [Equiv.apply_symm_apply] using
    (joinedRegisters_left l r ((joinedRegisters l r).symm b) i).symm

theorem split_joined_right (l r : Nat) (b : Register (joinQ l r))
    (i : Fin (r + 1)) : ((joinedRegisters l r).symm b).2 i = b (rightBankWire l r i) := by
  simpa only [Equiv.apply_symm_apply] using
    (joinedRegisters_right l r ((joinedRegisters l r).symm b) i).symm

theorem banks_disjoint (l r : Nat) (i : Fin (l + 1)) (j : Fin (r + 1)) :
    leftBankWire l r i ≠ rightBankWire l r j := by
  intro h
  have he := (joinWireEquiv l r).injective h
  have hv := congrArg Fin.val he
  change i.val = l + 1 + j.val at hv
  omega

def leftFrame (l r : Nat) : Frame l (joinQ l r) (Register r) where
  wire := leftBankWire l r
  split := (joinedRegisters l r).symm
  bit := split_joined_left l r
  update := by
    intro b i value
    apply Prod.ext
    · funext j
      change ((joinedRegisters l r).symm (Function.update b (leftBankWire l r i) value)).1 j =
        Function.update ((joinedRegisters l r).symm b).1 i value j
      rw [split_joined_left]
      by_cases h : j = i
      · subst j; simp
      · have he : leftBankWire l r j ≠ leftBankWire l r i :=
          fun he => h ((leftBankWire l r).injective he)
        simp [Function.update, h, he, split_joined_left]
    · funext j
      change ((joinedRegisters l r).symm (Function.update b (leftBankWire l r i) value)).2 j =
        ((joinedRegisters l r).symm b).2 j
      rw [split_joined_right, split_joined_right]
      exact Function.update_of_ne (Ne.symm (banks_disjoint l r i j)) _ _

def rightFrame (l r : Nat) : Frame r (joinQ l r) (Register l) where
  wire := rightBankWire l r
  split := (joinedRegisters l r).symm.trans (Equiv.prodComm _ _)
  bit := split_joined_right l r
  update := by
    intro b i value
    apply Prod.ext
    · funext j
      change ((joinedRegisters l r).symm (Function.update b (rightBankWire l r i) value)).2 j =
        Function.update ((joinedRegisters l r).symm b).2 i value j
      rw [split_joined_right]
      by_cases h : j = i
      · subst j; simp
      · have he : rightBankWire l r j ≠ rightBankWire l r i :=
          fun he => h ((rightBankWire l r).injective he)
        simp [Function.update, h, he, split_joined_right]
    · funext j
      change ((joinedRegisters l r).symm (Function.update b (rightBankWire l r i) value)).1 j =
        ((joinedRegisters l r).symm b).1 j
      rw [split_joined_left, split_joined_left]
      exact Function.update_of_ne (banks_disjoint l r j i) _ _

theorem joinedRegisters_zero (l r : Nat) :
    joinedRegisters l r ((fun _ => false), (fun _ => false)) = (fun _ => false) := by
  funext i
  change Fin.append (fun _ : Fin (l + 1) => false) (fun _ : Fin (r + 1) => false)
    ((joinWireEquiv l r).symm i) = false
  generalize (joinWireEquiv l r).symm i = j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp

theorem zeroState_tensor (l r : Nat) :
    zeroState (joinQ l r) = (leftFrame l r).tensor (zeroState l) (zeroState r) := by
  funext b
  have hz : b = (fun _ => false) ↔
      ((joinedRegisters l r).symm b).1 = (fun _ => false) ∧
      ((joinedRegisters l r).symm b).2 = (fun _ => false) := by
    constructor
    · intro h
      have he : (joinedRegisters l r).symm b = ((fun _ => false), (fun _ => false)) := by
        apply (joinedRegisters l r).injective
        simpa only [Equiv.apply_symm_apply, joinedRegisters_zero] using h
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · intro h
      have he : (joinedRegisters l r).symm b = ((fun _ => false), (fun _ => false)) :=
        Prod.ext h.1 h.2
      have hh := congrArg (joinedRegisters l r) he
      simpa only [Equiv.apply_symm_apply, joinedRegisters_zero] using hh
  simp only [zeroState, Frame.tensor, leftFrame]
  by_cases hl : ((joinedRegisters l r).symm b).1 = (fun _ => false)
  <;> by_cases hr : ((joinedRegisters l r).symm b).2 = (fun _ => false)
  <;> simp [hl, hr, hz]

theorem tensor_swap (l r : Nat) (ψ : Amplitude l) (φ : Amplitude r) :
    (leftFrame l r).tensor ψ φ = (rightFrame l r).tensor φ ψ := by
  funext b
  change ψ ((joinedRegisters l r).symm b).1 * φ ((joinedRegisters l r).symm b).2 =
    φ ((joinedRegisters l r).symm b).2 * ψ ((joinedRegisters l r).symm b).1
  exact mul_comm _ _

end NuSeal.QuantumOracleBackend
