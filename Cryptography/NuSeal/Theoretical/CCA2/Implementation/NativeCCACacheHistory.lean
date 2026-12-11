import Theoretical.CCA2.Implementation.NativeCCACacheCircuit
import Theoretical.CCA2.Implementation.NativeCCASparseCache
import Theoretical.Transfer.Classical.ClassicalOracleBackendResources

/-! Bridge the actual native lookup to the existing functional cache, while
retaining enabled query occurrences in newest-first order. Polynomial native
resources include literal code, control bits, storage wires and TM2 clock.
-/
namespace NuSeal.NativeCCA.CacheHistory
open NandArithmetic FiniteRealLaw WrapperResources
open PriorityCircuit CacheCircuit

def visible {k v : Nat} : List (Row k v) → List (Bits k × Bits v)
  | [] => []
  | row::rest => if row.1 then (row.2.1,row.2.2)::visible rest else visible rest

def answer {v : Nat} (fallback : Bits v) : Option (Bits v) → Bits (1+v)
  | none => pack false fallback
  | some value => pack true value

theorem listLookup_eq_sparse {k v : Nat} (query : Bits k) (fallback : Bits v) (rows : List (Row k v)) :
    listLookup query fallback rows = answer fallback (SparseCache.lookup (visible rows) query) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨enabled,key,value⟩
    cases enabled with
    | false => simpa only [listLookup,visible,Bool.false_and,Bool.false_eq_true,↓reduceIte] using ih
    | true =>
      by_cases hk : query = key <;> simp [listLookup,visible,SparseCache.lookup,answer,hk,ih]

/-- The physical primitive returns the same first visible match as the
existing cache lookup, including duplicate keys and conflicting values. -/
theorem native_lookup_refines {k v q : Nat} (query : Bits k) (fallback : Bits v)
    (rows : Fin q → Row k v) (tape : Bits 1) :
    (CacheCircuit.primitive k v q).run (encodeInput query fallback rows) tape =
      answer fallback (SparseCache.lookup (visible (List.ofFn rows).reverse) query) := by
  rw [primitive_encoded_run,listLookup_eq_sparse]

/-- Registering an enabled query occurrence updates the functional view;
disabled sites are absent from that view even when their stored bits vary. -/
theorem record_lookup {k v : Nat} (enabled : Bool) (query : Bits k) (value : Bits v)
    (history : List (Row k v)) :
    SparseCache.lookup (visible ((enabled,query,value)::history)) =
      if enabled then Function.update (SparseCache.lookup (visible history)) query (some value)
      else SparseCache.lookup (visible history) := by
  cases enabled <;> simp only [visible,Bool.false_eq_true,↓reduceIte,SparseCache.lookup_cons]

theorem duplicate_hit_keeps_cache {k v : Nat} (query : Bits k) (value : Bits v)
    (history : List (Row k v)) (hhit : SparseCache.lookup (visible history) query = some value) :
    SparseCache.lookup (visible ((true,query,value)::history)) = SparseCache.lookup (visible history) := by
  rw [record_lookup]
  simp only [↓reduceIte]
  rw [← hhit,Function.update_eq_self]

/-- A hit copies the old value while a miss uses the independent fresh row.
History still keeps the duplicate query position needed by table decryption. -/
theorem record_reused_or_fresh {k v : Nat} (query : Bits k) (fresh : Bits v)
    (history : List (Row k v)) :
    SparseCache.lookup (visible ((true,query,(SparseCache.lookup (visible history) query).getD fresh)::history)) =
      match SparseCache.lookup (visible history) query with
      | some _ => SparseCache.lookup (visible history)
      | none => Function.update (SparseCache.lookup (visible history)) query (some fresh) := by
  cases h : SparseCache.lookup (visible history) query with
  | none => simp only [Option.getD_none,record_lookup,↓reduceIte]
  | some value => exact duplicate_hit_keeps_cache query value history h

/-- The native framework's measured resource includes actual machine code,
control/advice, all tape/input/output bits, stored wires and execution clock.
This establishes more than a semantic step count for this lookup component. -/
theorem polynomial_lookup_family (k v q : Nat → Nat)
    (hk : PolynomiallyBounded k) (hv : PolynomiallyBounded v) (hq : PolynomiallyBounded q) :
    ClassicalOracleBackend.PolynomialFamily (fun N => CacheCircuit.primitive (k N) (v N) (q N)) := by
  have hrow := polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 1) hk) hv
  have hi := polynomiallyBounded_add hk (polynomiallyBounded_add hv (polynomiallyBounded_mul hq hrow))
  have hg := polynomiallyBounded_add (polynomiallyBounded_const 5)
    (polynomiallyBounded_mul hq
      (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 7) hk)
          (polynomiallyBounded_mul (polynomiallyBounded_const 8) hv)) (polynomiallyBounded_const 10)))
  apply ClassicalOracleBackend.polynomialFamily_of_dimensions
  · simpa only [inputWidth,rowWidth] using hi
  · exact polynomiallyBounded_const 1
  · exact polynomiallyBounded_add (polynomiallyBounded_const 1) hv
  · simpa only [CacheCircuit.primitive,CacheCircuit.circuit_gates] using hg

/-- The admitted native machine emits the logical lookup result, for every
input and either constant-synthesis bit, within one index-wide polynomial. -/
theorem physical_lookup_family (k v q : Nat → Nat)
    (hk : PolynomiallyBounded k) (hv : PolynomiallyBounded v) (hq : PolynomiallyBounded q) :
    ∃ bound : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (CacheCircuit.primitive (k N) (v N) (q N)).circuit).length ≤ bound.eval N ∧
      ∀ x : Bits (inputWidth (k N) (v N) (q N)), ∀ tape : Bits 1,
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (CacheCircuit.primitive (k N) (v N) (q N)).circuit)
          (List.ofFn (Fin.append x tape))
          (some (List.ofFn (listLookup (x ∘ queryWire (k N) (v N) (q N))
            (x ∘ fallbackWire (k N) (v N) (q N)) (List.ofFn (decodedRows x)).reverse)))
          (bound.eval N)) := by
  obtain ⟨bound,h⟩ := (polynomial_lookup_family k v q hk hv hq).physical
  refine ⟨bound,fun N => ⟨(h N).1,?_⟩⟩
  intro x tape
  have hp := (h N).2 x tape
  rw [CacheCircuit.primitive_run] at hp
  exact hp

end NuSeal.NativeCCA.CacheHistory
