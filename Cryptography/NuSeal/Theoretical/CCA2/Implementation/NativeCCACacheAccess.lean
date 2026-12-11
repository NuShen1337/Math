import Theoretical.CCA2.Implementation.NativeCCACacheHistory

set_option backward.isDefEq.respectTransparency false

/-! One actual guarded cache access, including recording the query occurrence.
The lookup is inlined once. Enabled hits reuse the previous value; misses use
the reserved fresh value. Disabled replies are zero and their row is invisible.
No uniqueness or correctness promise is imposed on the input history.
-/
namespace NuSeal.NativeCCA.CacheAccess
open NandArithmetic FiniteRealLaw WrapperResources
open PriorityCircuit CacheCircuit CacheHistory

def dataWidth (k v q : Nat) := 1 + inputWidth k v q
def rawWidth (k v q : Nat) := dataWidth k v q + 1
def outputWidth (k v q : Nat) := v + (q * rowWidth k v + rowWidth k v)

def enabledWire (k v q : Nat) : Fin (rawWidth k v q) :=
  ((0 : Fin 1).castAdd (inputWidth k v q)).castAdd 1

def lookupInput (k v q : Nat) : Fin (inputWidth k v q + 1) → Fin (rawWidth k v q) :=
  Fin.addCases (fun i => (i.natAdd 1).castAdd 1)
    (fun i => i.natAdd (dataWidth k v q))

def prepare (k v q : Nat) : Circuit (rawWidth k v q) (rawWidth k v q + v) :=
  ((Circuit.select id).fanout ((CacheCircuit.circuit k v q).relabel (lookupInput k v q))).mapOutput
    (Fin.addCases (fun i => i.castAdd (1+v))
      (fun i => (i.natAdd 1).natAdd (rawWidth k v q)))

def historyWire (k v q : Nat) (i : Fin (q * rowWidth k v)) : Fin (rawWidth k v q) :=
  (((i.natAdd v).natAdd k).natAdd 1).castAdd 1

def outputWire (k v q : Nat) : Fin (outputWidth k v q) → Fin (rawWidth k v q + v) :=
  Fin.addCases (Fin.natAdd (rawWidth k v q))
    (Fin.addCases (fun i => (historyWire k v q i).castAdd v)
      (Fin.addCases
        (Fin.addCases (fun _ : Fin 1 => (enabledWire k v q).castAdd v)
          (fun i => ((queryWire k v q i).natAdd 1).castAdd 1 |>.castAdd v))
        (Fin.natAdd (rawWidth k v q))))

def circuit (k v q : Nat) : Circuit (dataWidth k v q + 1) (outputWidth k v q) :=
  ((prepare k v q).comp (ClassicalOracleBackend.Gates.mask v (enabledWire k v q))).mapOutput
    (outputWire k v q)

def primitive (k v q : Nat) : ClassicalOracleBackend.Primitive (dataWidth k v q) (outputWidth k v q) :=
  ⟨1,circuit k v q⟩

def input {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v)
    (rows : Fin q → Row k v) : Bits (dataWidth k v q) :=
  Fin.append (fun _ : Fin 1 => enabled) (encodeInput query fresh rows)

def value {k v q : Nat} (query : Bits k) (fresh : Bits v) (rows : Fin q → Row k v) : Bits v :=
  fun i => listLookup query fresh (List.ofFn rows).reverse (i.natAdd 1)

def reply {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v)
    (rows : Fin q → Row k v) : Bits v := fun i => enabled && value query fresh rows i

def output {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v)
    (rows : Fin q → Row k v) : Bits (outputWidth k v q) :=
  let response := reply enabled query fresh rows
  Fin.append response (Fin.append
    (EncodedOracleDAG.Circuit.flattenBundle (fun i => encodeRow (rows i)))
    (encodeRow (enabled,query,response)))

theorem lookupInput_encoded {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v)
    (rows : Fin q → Row k v) (tape : Bits 1) :
    Fin.append (input enabled query fresh rows) tape ∘ lookupInput k v q =
      Fin.append (encodeInput query fresh rows) tape := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [lookupInput,input,dataWidth]

theorem prepare_encoded {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v)
    (rows : Fin q → Row k v) (tape : Bits 1) :
    (prepare k v q).eval (Fin.append (input enabled query fresh rows) tape) =
      Fin.append (Fin.append (input enabled query fresh rows) tape) (value query fresh rows) := by
  have hl : (CacheCircuit.circuit k v q).eval (Fin.append (encodeInput query fresh rows) tape) =
      listLookup query fresh (List.ofFn rows).reverse :=
    CacheCircuit.primitive_encoded_run query fresh rows tape
  simp only [prepare,Circuit.eval_mapOutput,Circuit.eval_fanout,Circuit.eval_select,
    Circuit.eval_relabel,lookupInput_encoded,Function.comp_id,hl]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simp only [Fin.addCases_right,Function.comp_apply,Fin.append_right]
    simp only [rawWidth,Fin.append_right]
    rfl

theorem primitive_encoded_run {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v)
    (rows : Fin q → Row k v) (tape : Bits 1) :
    (primitive k v q).run (input enabled query fresh rows) tape = output enabled query fresh rows := by
  change (circuit k v q).eval (Fin.append (input enabled query fresh rows) tape) = _
  rw [circuit,Circuit.eval_mapOutput,Circuit.eval_comp,prepare_encoded,
    ClassicalOracleBackend.Gates.eval_mask]
  have he : Fin.append (input enabled query fresh rows) tape (enabledWire k v q) = enabled := by
    simp [enabledWire,input]
  rw [he]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [outputWire,output,CacheAccess.reply]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [outputWire,output,historyWire,input,encodeInput]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp [outputWire,output,encodeRow,he]
        · simp only [outputWire,Function.comp_apply,Fin.addCases_right,Fin.addCases_left,
            output,Fin.append_right,Fin.append_left,encodeRow,input]
          exact congrFun (input_query query fresh rows) j
      · simp [outputWire,output,encodeRow,CacheAccess.reply]

theorem circuit_gates (k v q : Nat) :
    (circuit k v q).gates = 5 + q * (7*k+8*v+10) + 2*v := by
  simp [circuit,prepare,CacheCircuit.circuit_gates]

theorem primitive_law {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v)
    (rows : Fin q → Row k v) :
    (primitive k v q).law (input enabled query fresh rows) = FiniteRealLaw.pure
      (output enabled query fresh rows) := by
  apply eq_of_expect_eq
  intro test
  simp only [ClassicalOracleBackend.Primitive.law,expect_map,primitive_encoded_run,
    expect_const,expect_pure]

theorem value_eq_cached {k v q : Nat} (query : Bits k) (fresh : Bits v) (rows : Fin q → Row k v) :
    value query fresh rows = (SparseCache.lookup (visible (List.ofFn rows).reverse) query).getD fresh := by
  funext i
  unfold CacheAccess.value
  rw [listLookup_eq_sparse]
  cases SparseCache.lookup (visible (List.ofFn rows).reverse) query <;>
    simp [answer,pack]

theorem enabled_reply {k v q : Nat} (query : Bits k) (fresh : Bits v) (rows : Fin q → Row k v) :
    reply true query fresh rows =
      (SparseCache.lookup (visible (List.ofFn rows).reverse) query).getD fresh := by
  change (fun i => true && CacheAccess.value query fresh rows i) = _
  simp only [Bool.true_and]
  exact value_eq_cached query fresh rows

theorem disabled_reply {k v q : Nat} (query : Bits k) (fresh : Bits v) (rows : Fin q → Row k v) :
    reply false query fresh rows = fun _ => false := by
  change (fun i => false && CacheAccess.value query fresh rows i) = _
  simp only [Bool.false_and]

theorem recorded_cache {k v q : Nat} (enabled : Bool) (query : Bits k) (fresh : Bits v)
    (rows : Fin q → Row k v) :
    SparseCache.lookup (visible ((enabled,query,reply enabled query fresh rows)::(List.ofFn rows).reverse)) =
      if enabled then
        match SparseCache.lookup (visible (List.ofFn rows).reverse) query with
        | some _ => SparseCache.lookup (visible (List.ofFn rows).reverse)
        | none => Function.update (SparseCache.lookup (visible (List.ofFn rows).reverse)) query (some fresh)
      else SparseCache.lookup (visible (List.ofFn rows).reverse) := by
  cases enabled with
  | false => simp only [record_lookup,Bool.false_eq_true,↓reduceIte]
  | true =>
    simp only [↓reduceIte,enabled_reply]
    exact record_reused_or_fresh query fresh (List.ofFn rows).reverse

theorem polynomial_access_family (k v q : Nat → Nat)
    (hk : PolynomiallyBounded k) (hv : PolynomiallyBounded v) (hq : PolynomiallyBounded q) :
    ClassicalOracleBackend.PolynomialFamily (fun N => primitive (k N) (v N) (q N)) := by
  have hw := polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 1) hk) hv
  have hh := polynomiallyBounded_mul hq hw
  have hi := polynomiallyBounded_add (polynomiallyBounded_const 1)
    (polynomiallyBounded_add hk (polynomiallyBounded_add hv hh))
  have ho := polynomiallyBounded_add hv (polynomiallyBounded_add hh hw)
  have hg := polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_const 5)
      (polynomiallyBounded_mul hq (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 7) hk)
          (polynomiallyBounded_mul (polynomiallyBounded_const 8) hv)) (polynomiallyBounded_const 10))))
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) hv)
  apply ClassicalOracleBackend.polynomialFamily_of_dimensions
  · simpa only [dataWidth,inputWidth,rowWidth] using hi
  · exact polynomiallyBounded_const 1
  · simpa only [outputWidth,rowWidth] using ho
  · simpa only [primitive,circuit_gates] using hg

end NuSeal.NativeCCA.CacheAccess
