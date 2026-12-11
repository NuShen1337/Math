import Theoretical.CCA2.Implementation.NativeCCACacheAccess
import Theoretical.CCA2.Implementation.NativeCCAStatefulBackend

set_option backward.isDefEq.respectTransparency false

/-! Instantiate a stateful native transition with the actual cache circuit.
Only key, enable and previous history are runtime data. The fallback value is
a disjoint fair tape block; a hit ignores it, and disabled sites reveal none.
State rows are stored chronologically, including inactive syntactic positions.
-/
namespace NuSeal.NativeCCA.CacheTransition
open NandArithmetic FiniteRealLaw WrapperResources
open PriorityCircuit CacheCircuit

def stateWidth (k v q : Nat) := q * rowWidth k v
def inputWidth (k v q : Nat) := 1 + (k + stateWidth k v q)

def input {k v q : Nat} (enabled : Bool) (query : Bits k) (rows : Fin q → Row k v) :
    Bits (inputWidth k v q) :=
  Fin.append (fun _ : Fin 1 => enabled)
    (Fin.append query (EncodedOracleDAG.Circuit.flattenBundle (fun i => encodeRow (rows i))))

def labels (k v q : Nat) : Fin (CacheAccess.dataWidth k v q+1) → Fin (inputWidth k v q+(v+1)) :=
  Fin.addCases
    (Fin.addCases (fun i : Fin 1 => (i.castAdd (k+stateWidth k v q)).castAdd (v+1))
      (Fin.addCases (fun i => ((i.castAdd (stateWidth k v q)).natAdd 1).castAdd (v+1))
        (Fin.addCases (fun i => (i.castAdd 1).natAdd (inputWidth k v q))
          (fun i => ((i.natAdd k).natAdd 1).castAdd (v+1)))))
    (fun i => (i.natAdd v).natAdd (inputWidth k v q))

def appendRows {k v q : Nat} (rows : Fin q → Row k v) (row : Row k v) : Fin (q+1) → Row k v :=
  Fin.lastCases row rows

def chronologicalIndex (q width : Nat) : Fin ((q+1)*width) → Fin (q*width+width) :=
  fun i =>
    let pair := finProdFinEquiv.symm i
    Fin.lastCases (pair.2.natAdd (q*width))
      (fun row => (finProdFinEquiv (row,pair.2)).castAdd width) pair.1

theorem chronological_flatten {q width : Nat} (rows : Fin q → Bits width) (row : Bits width) :
    Fin.append (EncodedOracleDAG.Circuit.flattenBundle rows) row ∘ chronologicalIndex q width =
      EncodedOracleDAG.Circuit.flattenBundle (Fin.lastCases row rows) := by
  funext i
  obtain ⟨⟨r,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  induction r using Fin.lastCases with
  | last => simp [chronologicalIndex]
  | cast r => simp [chronologicalIndex]

def outputIndex (k v q : Nat) : Fin (v+stateWidth k v (q+1)) → Fin (CacheAccess.outputWidth k v q) :=
  Fin.addCases (Fin.castAdd (q*rowWidth k v+rowWidth k v))
    (fun i => (chronologicalIndex q (rowWidth k v) i).natAdd v)

def primitive (k v q : Nat) : ClassicalOracleBackend.Primitive
    (inputWidth k v q) (v+stateWidth k v (q+1)) :=
  ⟨v+1,((CacheAccess.circuit k v q).relabel (labels k v q)).mapOutput (outputIndex k v q)⟩

def output {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v) (rows : Fin q → Row k v) :
    Bits (v+stateWidth k v (q+1)) :=
  Fin.append (CacheAccess.reply enabled query fresh rows)
    (EncodedOracleDAG.Circuit.flattenBundle
      (fun i => encodeRow (appendRows rows (enabled,query,CacheAccess.reply enabled query fresh rows) i)))

theorem input_labels {k v q : Nat} (enabled : Bool) (query : Bits k) (rows : Fin q → Row k v)
    (fresh : Bits v) (seed : Bits 1) :
    Fin.append (input enabled query rows) (Fin.append fresh seed) ∘ labels k v q =
      Fin.append (CacheAccess.input enabled query fresh rows) seed := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [labels,input,CacheAccess.input]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [labels,input,CacheAccess.input,encodeInput]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp [labels,input,CacheAccess.input,encodeInput]
  · simp [labels]

theorem output_index {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v) (rows : Fin q → Row k v) :
    CacheAccess.output enabled query fresh rows ∘ outputIndex k v q = output enabled query fresh rows := by
  have hc := chronological_flatten (fun i => encodeRow (rows i))
    (encodeRow (enabled,query,CacheAccess.reply enabled query fresh rows))
  have he : (fun i => encodeRow (appendRows rows (enabled,query,CacheAccess.reply enabled query fresh rows) i)) =
      Fin.lastCases (encodeRow (enabled,query,CacheAccess.reply enabled query fresh rows)) (fun i => encodeRow (rows i)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [appendRows]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [outputIndex,CacheAccess.output,output]
  · simp only [outputIndex,Function.comp_apply,Fin.addCases_right,CacheAccess.output,Fin.append_right,output,he]
    exact congrFun hc j

/-- Pointwise refinement for every history and both values of the synthesis
bit. Even conflicting duplicate rows are resolved in the original order. -/
theorem primitive_run {k v q : Nat} (enabled : Bool) (query : Bits k) (rows : Fin q → Row k v)
    (fresh : Bits v) (seed : Bits 1) :
    (primitive k v q).run (input enabled query rows) (Fin.append fresh seed) =
      output enabled query fresh rows := by
  simp only [ClassicalOracleBackend.Primitive.run,primitive,NandArithmetic.Circuit.eval_mapOutput,
    NandArithmetic.Circuit.eval_relabel,input_labels]
  have h := CacheAccess.primitive_encoded_run enabled query fresh rows seed
  change (CacheAccess.circuit k v q).eval (Fin.append (CacheAccess.input enabled query fresh rows) seed) = _ at h
  change (CacheAccess.circuit k v q).eval _ ∘ outputIndex k v q = _
  rw [h,output_index]

theorem primitive_gates (k v q : Nat) :
    (primitive k v q).circuit.gates = 5+q*(7*k+8*v+10)+2*v := by
  simp [primitive,CacheAccess.circuit_gates]

/-- Exact transition distribution with a uniform fresh value. On hits or
inactive sites that entire fresh block is integrated out, not resampled. -/
theorem primitive_law {k v q : Nat} (enabled : Bool) (query : Bits k) (rows : Fin q → Row k v) :
    (primitive k v q).law (input enabled query rows) =
      (uniform (Bits v)).map (fun fresh => output enabled query fresh rows) := by
  apply eq_of_expect_eq
  intro test
  simp only [ClassicalOracleBackend.Primitive.law,primitive,expect_map]
  rw [ClassicalOracleBackend.expect_uniform_append]
  have h (fresh : Bits v) :
      (uniform (Bits 1)).expect (fun seed =>
        test ((primitive k v q).run (input enabled query rows) (Fin.append fresh seed))) =
      test (output enabled query fresh rows) := by
    simp only [primitive_run,expect_const]
  change (uniform (Bits v)).expect (fun fresh =>
    (uniform (Bits 1)).expect (fun seed =>
      test ((primitive k v q).run (input enabled query rows) (Fin.append fresh seed)))) = _
  simp only [h]

theorem appended_history {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v) (rows : Fin q → Row k v) :
    (List.ofFn (appendRows rows (enabled,query,CacheAccess.reply enabled query fresh rows))).reverse =
      (enabled,query,CacheAccess.reply enabled query fresh rows)::(List.ofFn rows).reverse := by
  rw [List.ofFn_succ_last,List.reverse_append]
  simp [appendRows]

theorem visible_cache_transition {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v) (rows : Fin q → Row k v) :
    SparseCache.lookup (CacheHistory.visible
      (List.ofFn (appendRows rows (enabled,query,CacheAccess.reply enabled query fresh rows))).reverse) =
      if enabled then
        match SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse) query with
        | some _ => SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse)
        | none => Function.update (SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse)) query (some fresh)
      else SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse) := by
  rw [appended_history]
  exact CacheAccess.recorded_cache enabled query fresh rows

def signature (k v : Nat) : EncodedOracleDAG.Signature where
  Op := Unit
  finite := inferInstance
  inputArity := fun _ => k
  outputArity := fun _ => v

def implementation (k v : Nat) : StatefulBackend.Implementation (signature k v) (stateWidth k v) :=
  fun q _ => primitive k v q

/-- Actual cached oracle adversaries, rather than a postulated efficient
finite kernel, have a single polynomial bound on their native realization. -/
theorem polynomial_cached_attackers (k v inputs outputs : Nat → Nat)
    (c : ∀ N, EncodedOracleDAG.Circuit (signature (k N) (v N)) (inputs N) (outputs N))
    (hk : PolynomiallyBounded k) (hv : PolynomiallyBounded v)
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hc : PolynomiallyBounded (fun N => (c N).program.constants))
    (hg : PolynomiallyBounded (fun N => (c N).program.gates))
    (hq : PolynomiallyBounded (fun N => (c N).program.calls)) :
    ClassicalOracleBackend.PolynomialFamily
      (fun N => StatefulBackend.compiledPrimitive (implementation (k N) (v N)) (c N)) := by
  let gateBound := fun N => 5+(c N).program.calls*(7*k N+8*v N+10)+2*v N
  have hbound : PolynomiallyBounded gateBound :=
    polynomiallyBounded_add
      (polynomiallyBounded_add (polynomiallyBounded_const 5)
        (polynomiallyBounded_mul hq (polynomiallyBounded_add
          (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 7) hk)
            (polynomiallyBounded_mul (polynomiallyBounded_const 8) hv)) (polynomiallyBounded_const 10))))
      (polynomiallyBounded_mul (polynomiallyBounded_const 2) hv)
  apply StatefulBackend.polynomial_compiled_family
    (fun N => implementation (k N) (v N)) c (fun N => v N+1) gateBound
    hi (by simpa only [stateWidth,Nat.zero_mul] using polynomiallyBounded_const 0) ho hc hg hq
    (polynomiallyBounded_add hv (polynomiallyBounded_const 1)) hbound
  · intro N q hq op
    exact le_rfl
  · intro N q hq op
    change (primitive (k N) (v N) q).circuit.gates ≤ _
    rw [primitive_gates]
    exact add_le_add (add_le_add le_rfl (Nat.mul_le_mul_right _ hq)) le_rfl

end NuSeal.NativeCCA.CacheTransition
