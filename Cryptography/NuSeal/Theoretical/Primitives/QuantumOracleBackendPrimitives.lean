import Theoretical.Transfer.Quantum.QuantumOracleBackendGates

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Finite quantum instruments with classical control and a derived Born law

The complete executable data are bounded wire indices and a finite instruction
list. Classical memory and quantum registers have different types. Every call
initializes private memory and the quantum register to zero. Measurement paths
are mathematical branch labels, not fair coins or a classical copy of a state.
Zero-weight paths are retained, so there is no postselection or division by a
branch probability. The returned law discards all private quantum workspace.

This module implements legal programs, not an interpreter for arbitrary input
descriptors. A descriptor-dependent attacker must supply one bounded program
which parses its ordinary classical descriptor input; it cannot supply an
uncharged host function selecting a different program for each descriptor.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG FiniteRealLaw
open scoped BigOperators

structure Configuration (c q : Nat) where
  classical : Bits c
  quantum : Amplitude q

def Configuration.zeroBranch {c q : Nat} (s : Configuration c q) : Configuration c q :=
  ⟨s.classical, fun _ => 0⟩

def deterministicBranch {c q : Nat} (s : Configuration c q) (branch : Bool) :
    Configuration c q := if branch then s.zeroBranch else s

theorem deterministicBranch_mass {c q : Nat} (s : Configuration c q) :
    (∑ branch : Bool, mass (deterministicBranch s branch).quantum) = mass s.quantum := by
  simp [deterministicBranch, Configuration.zeroBranch]

/-- The guard reads only classical memory. -/
inductive Guard (c : Nat)
  | always
  | bit (wire : Fin c)

def Guard.eval {c : Nat} : Guard c → Bits c → Bool
  | .always, _ => true
  | .bit i, a => a i

/-- Seven fixed operation kinds; CNOT's distinctness proof has no runtime data. -/
inductive Operation (c q : Nat)
  | gate (g : Gate q)
  | measure (target : Fin (q + 1)) (destination : Fin c)
  | nand (left right destination : Fin c)
  | set (destination : Fin c) (value : Bool)

structure Instruction (c q : Nat) where
  guard : Guard c
  operation : Operation c q

noncomputable def Operation.branch {c q : Nat} (op : Operation c q)
    (s : Configuration c q) (result : Bool) : Configuration c q :=
  match op with
  | .gate g => deterministicBranch ⟨s.classical, g.apply s.quantum⟩ result
  | .measure i dst => ⟨Function.update s.classical dst result, project i result s.quantum⟩
  | .nand l r dst => deterministicBranch
      ⟨Function.update s.classical dst (!(s.classical l && s.classical r)), s.quantum⟩ result
  | .set dst b => deterministicBranch ⟨Function.update s.classical dst b, s.quantum⟩ result

theorem Operation.branch_mass {c q : Nat} (op : Operation c q)
    (s : Configuration c q) :
    (∑ result : Bool, mass (op.branch s result).quantum) = mass s.quantum := by
  cases op with
  | gate g => simpa [branch] using (deterministicBranch_mass
      (Configuration.mk s.classical (g.apply s.quantum))).trans (g.mass_apply s.quantum)
  | measure i dst =>
      simpa [branch, Fintype.sum_bool, add_comm] using mass_project i s.quantum
  | nand l r dst => exact deterministicBranch_mass _
  | set dst b => exact deterministicBranch_mass _

noncomputable def Instruction.branch {c q : Nat} (i : Instruction c q)
    (s : Configuration c q) (result : Bool) : Configuration c q :=
  if i.guard.eval s.classical then i.operation.branch s result
  else deterministicBranch s result

theorem Instruction.branch_mass {c q : Nat} (i : Instruction c q)
    (s : Configuration c q) :
    (∑ result : Bool, mass (i.branch s result).quantum) = mass s.quantum := by
  cases h : i.guard.eval s.classical <;>
    simp only [branch, h, Bool.false_eq_true, ↓reduceIte]
  · exact deterministicBranch_mass s
  · exact i.operation.branch_mass s

/-- Finite straight-line code. Data-dependent guards implement classical control. -/
inductive Code (c q : Nat)
  | nil
  | cons (instruction : Instruction c q) (rest : Code c q)

namespace Code
variable {c q : Nat}

def length : Code c q → Nat
  | .nil => 0
  | .cons _ p => 1 + p.length

def Trace : Code c q → Type
  | .nil => Unit
  | .cons _ p => Bool × p.Trace

noncomputable instance traceFintype (p : Code c q) : Fintype p.Trace := by
  induction p with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons i p ih =>
      letI := ih
      exact inferInstanceAs (Fintype (Bool × p.Trace))

noncomputable def run : (p : Code c q) → Configuration c q → p.Trace → Configuration c q
  | .nil, s, _ => s
  | .cons i p, s, path => p.run (i.branch s path.1) path.2

/-- Conservation over every complete measurement path, including zero paths. -/
theorem run_mass (p : Code c q) (s : Configuration c q) :
    (∑ path : p.Trace, mass (p.run s path).quantum) = mass s.quantum := by
  induction p generalizing s with
  | nil => simp [Trace, run]
  | cons i p ih =>
      change (∑ path : Bool × p.Trace,
        mass (p.run (i.branch s path.1) path.2).quantum) = _
      rw [Fintype.sum_prod_type]
      simp only [ih]
      exact i.branch_mass s

def append : Code c q → Code c q → Code c q
  | .nil, p => p
  | .cons i p, r => .cons i (p.append r)

@[simp] theorem length_append (p r : Code c q) :
    (p.append r).length = p.length + r.length := by
  induction p with
  | nil => simp [append, length]
  | cons i p ih => simp [append, length, ih, Nat.add_assoc]

end Code

/-- No supplied semantic law, target correctness assertion, or claimed clock. -/
structure Primitive (inputs outputs : Nat) where
  classicalPrivate : Nat
  quantumExtra : Nat
  code : Code (inputs + classicalPrivate) quantumExtra
  output : Fin outputs → Fin (inputs + classicalPrivate)

def Primitive.initial {a b : Nat} (p : Primitive a b) (x : Bits a) :
    Configuration (a + p.classicalPrivate) p.quantumExtra :=
  ⟨Fin.append x (fun _ => false), zeroState p.quantumExtra⟩

noncomputable def Primitive.traceLaw {a b : Nat} (p : Primitive a b) (x : Bits a) :
    FiniteRealLaw p.code.Trace where
  weight path := mass (p.code.run (p.initial x) path).quantum
  nonneg _ := mass_nonneg _
  total := (p.code.run_mass (p.initial x)).trans (mass_zeroState _)

def Primitive.readOutput {a b : Nat} (p : Primitive a b)
    (s : Configuration (a + p.classicalPrivate) p.quantumExtra) : Bits b :=
  fun i => s.classical (p.output i)

/-- Exact Born output law; only measured/classical output bits survive the call. -/
noncomputable def Primitive.law {a b : Nat} (p : Primitive a b) (x : Bits a) :
    FiniteRealLaw (Bits b) :=
  (p.traceLaw x).map (fun path => p.readOutput (p.code.run (p.initial x) path))

theorem Primitive.law_expect {a b : Nat} (p : Primitive a b) (x : Bits a)
    (test : Bits b → ℝ) :
    (p.law x).expect test = ∑ path : p.code.Trace,
      mass (p.code.run (p.initial x) path).quantum *
        test (p.readOutput (p.code.run (p.initial x) path)) := by
  rw [law, expect_map]
  rfl

abbrev Implementation (σ : Signature) :=
  (op : σ.Op) → Primitive (σ.inputArity op) (σ.outputArity op)

noncomputable def semantics {σ : Signature} (impl : Implementation σ) : Semantics σ :=
  fun op => (impl op).law

end NuSeal.QuantumOracleBackend
