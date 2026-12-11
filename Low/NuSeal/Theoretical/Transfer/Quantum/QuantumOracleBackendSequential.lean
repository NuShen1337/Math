import Theoretical.Primitives.QuantumOracleBackendPrimitives

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Exact sequential composition of finite quantum code

Appending instruction lists concatenates every complete branch trace, including
zero-weight deterministic and measurement branches. The proofs below reindex
the actual interpreter; they do not postulate a law for a compiled program.

Expectations use the mass of the final unnormalized state. Consequently the
append rule sums continuation expectations over prefix traces without a second
factor for the prefix mass. A separate continuation rule recovers the familiar
weighted expectation when the continuation's mass factor has been proved.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG FiniteRealLaw
open scoped BigOperators

@[simp] theorem Gate.apply_zero {q : Nat} (g : Gate q) :
    g.apply (fun _ => 0) = (fun _ => 0) := by
  cases g <;> funext b <;> simp [Gate.apply, hadamard, phase]

theorem Operation.branch_quantum_zero {c q : Nat} (op : Operation c q)
    (s : Configuration c q) (h : s.quantum = fun _ => 0) (result : Bool) :
    (op.branch s result).quantum = (fun _ => 0) := by
  cases op <;> cases result <;>
    simp [Operation.branch, deterministicBranch, Configuration.zeroBranch, h]
  all_goals funext b; simp [NuSeal.QuantumOracleBackend.project]

theorem Instruction.branch_quantum_zero {c q : Nat} (i : Instruction c q)
    (s : Configuration c q) (h : s.quantum = fun _ => 0) (result : Bool) :
    (i.branch s result).quantum = (fun _ => 0) := by
  cases hg : i.guard.eval s.classical
  · cases result <;> simp [Instruction.branch, hg, deterministicBranch,
      Configuration.zeroBranch, h]
  · simpa only [Instruction.branch, hg, ↓reduceIte] using
      i.operation.branch_quantum_zero s h result

namespace Code
variable {c q : Nat}

theorem append_assoc (p r t : Code c q) :
    (p.append r).append t = p.append (r.append t) := by
  induction p with
  | nil => rfl
  | cons i p ih => simp only [append, ih]

/-- Concatenation is a bijection on all branch labels, not just positive paths. -/
def traceAppendEquiv : (p r : Code c q) → p.Trace × r.Trace ≃ (p.append r).Trace
  | .nil, r => Equiv.punitProd r.Trace
  | .cons _ p, r =>
      (Equiv.prodAssoc Bool p.Trace r.Trace).trans
        ((Equiv.refl Bool).prodCongr (p.traceAppendEquiv r))

/-- The concatenated interpreter is exactly the two consecutive interpreters. -/
theorem run_append (p r : Code c q) (s : Configuration c q)
    (beforePath : p.Trace) (afterPath : r.Trace) :
    (p.append r).run s (p.traceAppendEquiv r (beforePath, afterPath)) =
      r.run (p.run s beforePath) afterPath := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih => exact ih (i.branch s beforePath.1) beforePath.2

/-- Exact finite reindexing of a sum over a concatenated branch trace. -/
theorem sum_trace_append {α : Type*} [AddCommMonoid α]
    (p r : Code c q) (f : (p.append r).Trace → α) :
    (∑ path, f path) =
      ∑ beforePath : p.Trace, ∑ afterPath : r.Trace,
        f (p.traceAppendEquiv r (beforePath, afterPath)) := by
  rw [← Equiv.sum_comp (p.traceAppendEquiv r) f, Fintype.sum_prod_type]

theorem run_quantum_zero (p : Code c q) (s : Configuration c q)
    (h : s.quantum = fun _ => 0) (path : p.Trace) :
    (p.run s path).quantum = (fun _ => 0) := by
  induction p generalizing s with
  | nil => exact h
  | cons i p ih =>
      exact ih (i.branch s path.1) (i.branch_quantum_zero s h path.1) path.2

/-- Unnormalized Born-weighted expectation of a final-configuration test. -/
noncomputable def expectOutput (p : Code c q) (s : Configuration c q)
    (test : Configuration c q → ℝ) : ℝ :=
  ∑ path : p.Trace, mass (p.run s path).quantum * test (p.run s path)

@[simp] theorem expectOutput_nil (s : Configuration c q)
    (test : Configuration c q → ℝ) :
    (Code.nil : Code c q).expectOutput s test = mass s.quantum * test s := by
  simp [expectOutput, Trace, run]

theorem expectOutput_cons (i : Instruction c q) (p : Code c q)
    (s : Configuration c q) (test : Configuration c q → ℝ) :
    (Code.cons i p).expectOutput s test =
      ∑ result : Bool, p.expectOutput (i.branch s result) test := by
  change (∑ path : Bool × p.Trace,
    mass (p.run (i.branch s path.1) path.2).quantum *
      test (p.run (i.branch s path.1) path.2)) = _
  rw [Fintype.sum_prod_type]
  rfl

/-- Fubini for complete traces. Intermediate branch mass is already carried by
the continuation's unnormalized quantum input, so it is not multiplied again. -/
theorem expectOutput_append (p r : Code c q) (s : Configuration c q)
    (test : Configuration c q → ℝ) :
    (p.append r).expectOutput s test =
      ∑ beforePath : p.Trace, r.expectOutput (p.run s beforePath) test := by
  unfold expectOutput
  rw [sum_trace_append]
  simp only [run_append]

theorem expectOutput_append_of_continuation (p r : Code c q)
    (s : Configuration c q) (test continuation : Configuration c q → ℝ)
    (h : ∀ t, r.expectOutput t test = mass t.quantum * continuation t) :
    (p.append r).expectOutput s test = p.expectOutput s continuation := by
  rw [expectOutput_append]
  simp only [h]
  rfl

theorem expectOutput_zero (p : Code c q) (s : Configuration c q)
    (h : s.quantum = fun _ => 0) (test : Configuration c q → ℝ) :
    p.expectOutput s test = 0 := by
  simp [expectOutput, p.run_quantum_zero s h]

@[simp] theorem expectOutput_zeroBranch (p : Code c q) (s : Configuration c q)
    (test : Configuration c q → ℝ) : p.expectOutput s.zeroBranch test = 0 :=
  p.expectOutput_zero s.zeroBranch rfl test

@[simp] theorem expectOutput_const (p : Code c q) (s : Configuration c q) (a : ℝ) :
    p.expectOutput s (fun _ => a) = mass s.quantum * a := by
  unfold expectOutput
  rw [← Finset.sum_mul, run_mass]

theorem expectOutput_add (p : Code c q) (s : Configuration c q)
    (f g : Configuration c q → ℝ) :
    p.expectOutput s (fun t => f t + g t) =
      p.expectOutput s f + p.expectOutput s g := by
  simp [expectOutput, mul_add, Finset.sum_add_distrib]

theorem expectOutput_mul (p : Code c q) (s : Configuration c q)
    (f : Configuration c q → ℝ) (a : ℝ) :
    p.expectOutput s (fun t => f t * a) = p.expectOutput s f * a := by
  simp only [expectOutput, ← mul_assoc, Finset.sum_mul]

theorem expectOutput_congr (p : Code c q) (s : Configuration c q)
    (f g : Configuration c q → ℝ)
    (h : ∀ path : p.Trace, f (p.run s path) = g (p.run s path)) :
    p.expectOutput s f = p.expectOutput s g := by
  simp only [expectOutput, h]

/-- Discard all quantum workspace and observe only ordinary classical memory. -/
noncomputable def expectClassical (p : Code c q) (s : Configuration c q)
    (test : Bits c → ℝ) : ℝ := p.expectOutput s (fun t => test t.classical)

theorem expectClassical_append (p r : Code c q) (s : Configuration c q)
    (test : Bits c → ℝ) :
    (p.append r).expectClassical s test =
      ∑ beforePath : p.Trace, r.expectClassical (p.run s beforePath) test :=
  p.expectOutput_append r s (fun t => test t.classical)

end Code

/-- The primitive's already-derived output law agrees with the code expectation. -/
theorem Primitive.law_expectOutput {a b : Nat} (p : Primitive a b) (x : Bits a)
    (test : Bits b → ℝ) :
    (p.law x).expect test = p.code.expectOutput (p.initial x)
      (fun s => test (p.readOutput s)) := p.law_expect x test

end NuSeal.QuantumOracleBackend

#print axioms NuSeal.QuantumOracleBackend.Code.traceAppendEquiv
#print axioms NuSeal.QuantumOracleBackend.Code.run_append
#print axioms NuSeal.QuantumOracleBackend.Code.sum_trace_append
#print axioms NuSeal.QuantumOracleBackend.Code.expectOutput_append
#print axioms NuSeal.QuantumOracleBackend.Code.expectOutput_append_of_continuation
#print axioms NuSeal.QuantumOracleBackend.Code.expectOutput_zero
#print axioms NuSeal.QuantumOracleBackend.Primitive.law_expectOutput
