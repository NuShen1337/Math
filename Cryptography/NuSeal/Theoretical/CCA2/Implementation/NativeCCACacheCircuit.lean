import Theoretical.CCA2.Implementation.NativeCCAPriorityCircuit
import Theoretical.Primitives.ClassicalOracleBackendPrimitives
import Theoretical.Circuits.EncodedOracleDAGBundle

set_option backward.isDefEq.respectTransparency false

/-! Native cache lookup with total fixed-width encoding and generated pins.
The only extra tape bit supplies a seed for NAND constant synthesis; either
seed value gives the same result. All cache bits are ordinary runtime inputs.
-/
namespace NuSeal.NativeCCA.CacheCircuit
open NandArithmetic FiniteRealLaw
open PriorityCircuit

def pinned {n : Nat} (x : Bits n) : Bits (n+2) :=
  Fin.append x (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => false))

def attachPins (n : Nat) : Circuit (n+1) (n+2) :=
  (Circuit.select (Fin.castAdd 1)).fanout
    (((ClassicalOracleBackend.Gates.constant true).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd n)).fanout
      ((ClassicalOracleBackend.Gates.constant false).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd n)))

theorem attachPins_eval {n : Nat} (x : Bits n) (seed : Bool) :
    (attachPins n).eval (Fin.append x (fun _ : Fin 1 => seed)) = pinned x := by
  have hc (bit : Bool) (a : Bits 1) : (ClassicalOracleBackend.Gates.constant bit).eval a =
      fun _ : Fin 1 => bit := by
    funext i
    exact ClassicalOracleBackend.Gates.eval_constant bit a i
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [attachPins,pinned,Function.comp_def,hc]
  · refine Fin.addCases (n := 1) (m := 1) (fun k => ?_) (fun k => ?_) j <;> simp [attachPins,pinned,Function.comp_def,hc]

theorem attachPins_gates (n : Nat) : (attachPins n).gates = 5 := by
  simp [attachPins,ClassicalOracleBackend.Gates.constantCost]

def withConstants {n m : Nat} (c : Circuit (n+2) m) : Circuit (n+1) m := (attachPins n).comp c

theorem withConstants_eval {n m : Nat} (c : Circuit (n+2) m) (x : Bits n) (seed : Bool) :
    (withConstants c).eval (Fin.append x (fun _ : Fin 1 => seed)) = c.eval (pinned x) := by
  rw [withConstants,Circuit.eval_comp,attachPins_eval]

theorem withConstants_gates {n m : Nat} (c : Circuit (n+2) m) :
    (withConstants c).gates = 5+c.gates := by simp [withConstants,attachPins_gates]

theorem pinned_one {n : Nat} (x : Bits n) : pinned x ((0 : Fin 2).natAdd n) = true := by
  rw [pinned,Fin.append_right]
  rfl
theorem pinned_zero {n : Nat} (x : Bits n) : pinned x ((1 : Fin 2).natAdd n) = false := by
  rw [pinned,Fin.append_right]
  rfl

def rowWidth (k v : Nat) := (1+k)+v
def inputWidth (k v q : Nat) := k+(v+q*rowWidth k v)

def queryWire (k v q : Nat) (i : Fin k) : Fin (inputWidth k v q) := i.castAdd (v+q*rowWidth k v)
def fallbackWire (k v q : Nat) (i : Fin v) : Fin (inputWidth k v q) := (i.castAdd (q*rowWidth k v)).natAdd k
def rowWire (k v q : Nat) (i : Fin q) (j : Fin (rowWidth k v)) : Fin (inputWidth k v q) :=
  ((finProdFinEquiv (i,j)).natAdd v).natAdd k
def occupiedWire (k v q : Nat) (i : Fin q) : Fin (inputWidth k v q) :=
  rowWire k v q i (((0 : Fin 1).castAdd k).castAdd v)
def keyWire (k v q : Nat) (i : Fin q) (j : Fin k) : Fin (inputWidth k v q) :=
  rowWire k v q i ((j.natAdd 1).castAdd v)
def valueWire (k v q : Nat) (i : Fin q) (j : Fin v) : Fin (inputWidth k v q) :=
  rowWire k v q i (j.natAdd (1+k))

def encodeRow {k v : Nat} (row : Row k v) : Bits (rowWidth k v) :=
  Fin.append (Fin.append (fun _ : Fin 1 => row.1) row.2.1) row.2.2

def encodeInput {k v q : Nat} (query : Bits k) (fallback : Bits v) (rows : Fin q → Row k v) :
    Bits (inputWidth k v q) :=
  Fin.append query (Fin.append fallback (EncodedOracleDAG.Circuit.flattenBundle (fun i => encodeRow (rows i))))

def decodedRows {k v q : Nat} (x : Bits (inputWidth k v q)) : Fin q → Row k v :=
  fun i => (x (occupiedWire k v q i),x ∘ keyWire k v q i,x ∘ valueWire k v q i)

theorem input_query {k v q : Nat} (query : Bits k) (fallback : Bits v) (rows : Fin q → Row k v) :
    encodeInput query fallback rows ∘ queryWire k v q = query := by
  funext i
  simp [encodeInput,queryWire]

theorem input_fallback {k v q : Nat} (query : Bits k) (fallback : Bits v) (rows : Fin q → Row k v) :
    encodeInput query fallback rows ∘ fallbackWire k v q = fallback := by
  funext i
  simp [encodeInput,fallbackWire]

theorem input_rows {k v q : Nat} (query : Bits k) (fallback : Bits v) (rows : Fin q → Row k v) :
    decodedRows (encodeInput query fallback rows) = rows := by
  funext i
  apply Prod.ext
  · simp [decodedRows,encodeInput,occupiedWire,rowWire,encodeRow]
  · apply Prod.ext
    · funext j
      simp [decodedRows,encodeInput,keyWire,rowWire,encodeRow,Function.comp_def]
    · funext j
      simp [decodedRows,encodeInput,valueWire,rowWire,encodeRow,Function.comp_def]

def circuit (k v q : Nat) : Circuit (inputWidth k v q+1) (1+v) :=
  withConstants (PriorityCircuit.lookup ((0 : Fin 2).natAdd (inputWidth k v q))
    ((1 : Fin 2).natAdd (inputWidth k v q))
    (fun i => (occupiedWire k v q i).castAdd 2)
    (fun i => (queryWire k v q i).castAdd 2)
    (fun i j => (keyWire k v q i j).castAdd 2)
    (fun i j => (valueWire k v q i j).castAdd 2)
    (fun i => (fallbackWire k v q i).castAdd 2))

/-- All runtime bit strings are covered, without promises about cache
uniqueness, occupancy patterns, key validity or the extra seed bit. -/
theorem circuit_eval (k v q : Nat) (x : Bits (inputWidth k v q)) (seed : Bool) :
    (circuit k v q).eval (Fin.append x (fun _ : Fin 1 => seed)) =
      listLookup (x ∘ queryWire k v q) (x ∘ fallbackWire k v q) (List.ofFn (decodedRows x)).reverse := by
  rw [circuit,withConstants_eval,PriorityCircuit.lookup_eval _ _ _ _ _ _ _ (pinned x) (pinned_one x) (pinned_zero x)]
  simp only [pinned,Fin.append_left,Function.comp_def]
  exact result_eq_listLookup _ _ (decodedRows x)

theorem circuit_gates (k v q : Nat) : (circuit k v q).gates = 5+q*(7*k+8*v+10) := by
  simp only [circuit,withConstants_gates,PriorityCircuit.lookup_gates]

def primitive (k v q : Nat) : ClassicalOracleBackend.Primitive (inputWidth k v q) (1+v) :=
  ⟨1,circuit k v q⟩

theorem primitive_run (k v q : Nat) (x : Bits (inputWidth k v q)) (tape : Bits 1) :
    (primitive k v q).run x tape =
      listLookup (x ∘ queryWire k v q) (x ∘ fallbackWire k v q) (List.ofFn (decodedRows x)).reverse := by
  have ht : tape = fun _ : Fin 1 => tape 0 := by funext i; congr 1; exact Fin.eq_zero i
  rw [ht]
  exact circuit_eval k v q x (tape 0)

theorem primitive_encoded_run {k v q : Nat} (query : Bits k) (fallback : Bits v)
    (rows : Fin q → Row k v) (tape : Bits 1) :
    (primitive k v q).run (encodeInput query fallback rows) tape =
      listLookup query fallback (List.ofFn rows).reverse := by
  rw [primitive_run,input_query,input_fallback,input_rows]

/-- The extra raw bit is semantically irrelevant: the native probability
kernel is exactly the deterministic logical lookup. -/
theorem primitive_law (k v q : Nat) (x : Bits (inputWidth k v q)) :
    (primitive k v q).law x = FiniteRealLaw.pure
      (listLookup (x ∘ queryWire k v q) (x ∘ fallbackWire k v q) (List.ofFn (decodedRows x)).reverse) := by
  apply eq_of_expect_eq
  intro test
  simp only [ClassicalOracleBackend.Primitive.law,expect_map,primitive_run,expect_const,expect_pure]

end NuSeal.NativeCCA.CacheCircuit
