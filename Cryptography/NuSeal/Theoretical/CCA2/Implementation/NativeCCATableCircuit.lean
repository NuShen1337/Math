import Theoretical.CCA2.Implementation.NativeCCATableWiring
import Theoretical.Transfer.Classical.ClassicalOracleBackendResources

set_option backward.isDefEq.respectTransparency false

/-! Actual NAND table decryption. Authentication for the requested masked bit
is selected once per stored bit, then a newest-first matcher chooses a pad.
The entire challenge is compared, and rejection has canonical zero payload.
-/
namespace NuSeal.NativeCCA.TableCircuit
open NandArithmetic FiniteRealLaw
open PriorityCircuit TableLogic TableWiring
open scoped BigOperators

def authBit (c t q : Nat) (index : Fin (q*t)) : Circuit (baseWidth c t q) 1 :=
  let pair := finProdFinEquiv.symm index
  GarblingCircuit.chooseBit
    (Circuit.select (fun _ : Fin 1 => request c t q (maskedWire c t)))
    (Circuit.select (fun _ : Fin 1 => row c t q pair.1 (authTrueIndex c t pair.2)))
    (Circuit.select (fun _ : Fin 1 => row c t q pair.1 (authFalseIndex c t pair.2)))

def prepare (c t q : Nat) : Circuit (baseWidth c t q) (preparedWidth c t q) :=
  (Circuit.select id).fanout (ClassicalOracleBackend.Gates.bundle (q*t) (authBit c t q))

def prepared {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) :
    Bits (preparedWidth c t q) :=
  Fin.append (CacheCircuit.pinned (TableWiring.input e p cipher ch rows))
    (EncodedOracleDAG.Circuit.flattenBundle (fun i => (rows i).authentication cipher.masked))

theorem prepare_encoded {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) :
    (prepare c t q).eval (CacheCircuit.pinned (TableWiring.input e p cipher ch rows)) = prepared e p cipher ch rows := by
  simp only [prepare,Circuit.eval_fanout,Circuit.eval_select,Function.comp_id,ClassicalOracleBackend.Gates.eval_bundle,prepared]
  congr 1
  funext i
  obtain ⟨⟨r,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  have hr := congrFun (input_row e p cipher ch rows r)
  have hc := congrFun (input_request e p cipher ch rows)
  simp only [Function.comp_apply] at hr hc
  simp only [authBit,Equiv.symm_apply_apply,GarblingCircuit.chooseBit_eval,Circuit.eval_select,
    Function.comp_apply,hr,hc,cipher_masked,row_authTrue,row_authFalse,
    EncodedOracleDAG.Circuit.flattenBundle_apply]
  cases cipher.masked <;> rfl

theorem prepare_gates (c t q : Nat) : (prepare c t q).gates = 8*(q*t) := by
  simp [prepare,ClassicalOracleBackend.Gates.gates_bundle,authBit]
  ring

def queryKey (c t q : Nat) : Fin (matchWidth c t) → Fin (preparedWidth c t q) :=
  Fin.addCases (fun i => (request c t q (coreWire c t i)).castAdd (q*t))
    (Fin.addCases (fun i => (request c t q (confirmationWire c t i)).castAdd (q*t))
      (fun i => (request c t q (authenticationWire c t i)).castAdd (q*t)))

def cachedKey (c t q : Nat) (r : Fin q) : Fin (matchWidth c t) → Fin (preparedWidth c t q) :=
  Fin.addCases (fun i => (row c t q r (coreIndex c t i)).castAdd (q*t))
    (Fin.addCases (fun i => (row c t q r (confirmationIndex c t i)).castAdd (q*t))
      (fun i => (finProdFinEquiv (r,i)).natAdd (baseWidth c t q)))

def lookup (c t q : Nat) : Circuit (preparedWidth c t q) 2 :=
  PriorityCircuit.lookup ((one c t q).castAdd (q*t)) ((zero c t q).castAdd (q*t))
    (fun r => (row c t q r (occupiedIndex c t)).castAdd (q*t))
    (queryKey c t q) (cachedKey c t q)
    (fun r => fun _ : Fin 1 => (row c t q r (padIndex c t)).castAdd (q*t))
    (fun _ : Fin 1 => (zero c t q).castAdd (q*t))

theorem prepared_query {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) :
    prepared e p cipher ch rows ∘ queryKey c t q = cipherKey cipher := by
  have hc := congrFun (input_request e p cipher ch rows)
  simp only [Function.comp_apply] at hc
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [prepared,queryKey,cipherKey,Function.comp_apply,Fin.addCases_left,Fin.append_left,hc,cipher_core]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [prepared,queryKey,cipherKey,Function.comp_apply,Fin.addCases_right,Fin.addCases_left,
        Fin.append_right,Fin.append_left,hc,cipher_confirmation]
    · simp only [prepared,queryKey,cipherKey,Function.comp_apply,Fin.addCases_right,
        Fin.append_right,Fin.append_left,hc,cipher_authentication]

theorem prepared_cached {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) (r : Fin q) :
    prepared e p cipher ch rows ∘ cachedKey c t q r = rowKey (rows r) cipher.masked := by
  have hr := congrFun (input_row e p cipher ch rows r)
  simp only [Function.comp_apply] at hr
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [prepared,cachedKey,rowKey,Function.comp_apply,Fin.addCases_left,Fin.append_left,hr,row_core]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [prepared,cachedKey,rowKey,Function.comp_apply,Fin.addCases_right,Fin.addCases_left,
        Fin.append_right,Fin.append_left,hr,row_confirmation]
    · simp only [prepared,cachedKey,rowKey,Function.comp_apply,Fin.addCases_right,
        Fin.append_right,EncodedOracleDAG.Circuit.flattenBundle_apply]

theorem lookup_encoded {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) :
    (lookup c t q).eval (prepared e p cipher ch rows) =
      listLookup (cipherKey cipher) (fun _ : Fin 1 => false)
        ((List.ofFn rows).reverse.map (candidate cipher)) := by
  have ho : prepared e p cipher ch rows ((one c t q).castAdd (q*t)) = true := by
    simp [prepared,one,CacheCircuit.pinned_one]
  have hz : prepared e p cipher ch rows ((zero c t q).castAdd (q*t)) = false := by
    simp [prepared,zero,CacheCircuit.pinned_zero]
  rw [lookup,PriorityCircuit.lookup_eval _ _ _ _ _ _ _ _ ho hz]
  have hr := fun r => congrFun (input_row e p cipher ch rows r)
  simp only [Function.comp_apply] at hr
  simp only [prepared_query,prepared_cached]
  have hv : (fun r => prepared e p cipher ch rows ∘
      fun _ : Fin 1 => (row c t q r (padIndex c t)).castAdd (q*t)) =
      fun r => fun _ : Fin 1 => (rows r).pad := by
    funext r j
    simp only [Function.comp_apply,prepared,Fin.append_left,hr,row_pad]
  have hf : (prepared e p cipher ch rows ∘
      fun _ : Fin 1 => (zero c t q).castAdd (q*t)) = fun _ : Fin 1 => false := by
    funext j
    simp [prepared,zero,CacheCircuit.pinned_zero]
  rw [hv,hf]
  simp only [prepared,Fin.append_left,hr,row_occupied]
  have h := result_eq_listLookup (cipherKey cipher) (fun _ : Fin 1 => false) (fun r => candidate cipher (rows r))
  simpa only [candidate,List.map_ofFn,List.map_reverse,Function.comp_def] using h

theorem lookup_gates (c t q : Nat) : (lookup c t q).gates = q*(7*(c+(t+t))+18) := by
  simp only [lookup,PriorityCircuit.lookup_gates,matchWidth]

def andGate {n : Nat} (a b : Circuit n 1) : Circuit n 1 := (a.fanout b).comp Circuit.and

@[simp] theorem andGate_eval {n : Nat} (a b : Circuit n 1) (x : Bits n) :
    (andGate a b).eval x 0 = (a.eval x 0 && b.eval x 0) := by
  simp [andGate,Fin.append,Fin.addCases]

@[simp] theorem andGate_gates {n : Nat} (a b : Circuit n 1) :
    (andGate a b).gates = a.gates+b.gates+2 := by simp [andGate]

def xorGate {n : Nat} (a b : Circuit n 1) : Circuit n 1 := (a.fanout b).comp Circuit.xor

@[simp] theorem xorGate_eval {n : Nat} (a b : Circuit n 1) (x : Bits n) :
    (xorGate a b).eval x 0 = Bool.xor (a.eval x 0) (b.eval x 0) := by
  simp [xorGate,Fin.append,Fin.addCases]

@[simp] theorem xorGate_gates {n : Nat} (a b : Circuit n 1) :
    (xorGate a b).gates = a.gates+b.gates+4 := by simp [xorGate]

def accepted (c t q : Nat) : Circuit (preparedWidth c t q+2) 1 :=
  let proj := fun i : Fin (baseWidth c t q) => (i.castAdd (q*t)).castAdd 2
  let equal := equalWords (proj (one c t q))
    (fun i => proj (request c t q i)) (fun i => proj (challenge c t q i))
  andGate
    (andGate (Circuit.select (fun _ : Fin 1 => proj (enabled c t q)))
      ((andGate (Circuit.select (fun _ : Fin 1 => proj (phase c t q))) equal).comp Circuit.not))
    (Circuit.select (fun _ : Fin 1 => (0 : Fin 2).natAdd (preparedWidth c t q)))

def finish (c t q : Nat) : Circuit ((preparedWidth c t q+2)+1) 2 :=
  let acceptWire := Fin.last (preparedWidth c t q+2)
  let masked := (((request c t q (maskedWire c t)).castAdd (q*t)).castAdd 2).castAdd 1
  let pad := ((1 : Fin 2).natAdd (preparedWidth c t q)).castAdd 1
  let value := andGate (Circuit.select (fun _ : Fin 1 => acceptWire))
    (xorGate (Circuit.select (fun _ : Fin 1 => masked)) (Circuit.select (fun _ : Fin 1 => pad)))
  (Circuit.select (fun _ : Fin 1 => acceptWire)).fanout value

def body (c t q : Nat) : Circuit (preparedWidth c t q) 2 :=
  ((Circuit.select id).fanout (lookup c t q)).comp
    (((Circuit.select id).fanout (accepted c t q)).comp (finish c t q))

def primitive (c t q : Nat) : ClassicalOracleBackend.Primitive (dataWidth c t q) 2 :=
  ⟨1,CacheCircuit.withConstants ((prepare c t q).comp (body c t q))⟩

theorem accepted_encoded {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t)
    (rows : Fin q → TableLogic.Row c t) (selection : Bits 2) :
    (accepted c t q).eval (Fin.append (prepared e p cipher ch rows) selection) 0 =
      ((e && !(p && decide (cipher = ch))) && selection 0) := by
  let x := Fin.append (prepared e p cipher ch rows) selection
  let proj := fun i : Fin (baseWidth c t q) => (i.castAdd (q*t)).castAdd 2
  have hp (i : Fin (baseWidth c t q)) : x (proj i) = CacheCircuit.pinned (TableWiring.input e p cipher ch rows) i := by
    simp [x,proj,prepared]
  have ho : x (proj (one c t q)) = true := by simp [hp,one,CacheCircuit.pinned_one]
  have hr : x ∘ (fun i => proj (request c t q i)) = encodeCipher cipher := by
    funext i
    simp only [Function.comp_apply,hp]
    exact congrFun (input_request e p cipher ch rows) i
  have hc : x ∘ (fun i => proj (challenge c t q i)) = encodeCipher ch := by
    funext i
    simp only [Function.comp_apply,hp]
    exact congrFun (input_challenge e p cipher ch rows) i
  have heq : (equalWords (proj (one c t q)) (fun i => proj (request c t q i))
      (fun i => proj (challenge c t q i))).eval x 0 = decide (cipher = ch) := by
    apply Bool.eq_iff_iff.mpr
    rw [equalWords_true _ _ _ x ho,hr,hc,decide_eq_true_eq]
    exact encode_injective.eq_iff
  change (accepted c t q).eval x 0 = _
  simp only [accepted,andGate_eval,Circuit.eval_comp,Circuit.eval_not,Circuit.eval_select,
    Function.comp_apply]
  change ((x (proj (enabled c t q)) && !(x (proj (phase c t q)) &&
    (equalWords (proj (one c t q)) (fun i => proj (request c t q i))
      (fun i => proj (challenge c t q i))).eval x 0)) && x ((0 : Fin 2).natAdd (preparedWidth c t q))) = _
  rw [heq,hp,hp,input_enabled,input_phase]
  simp [x]

theorem finish_encoded {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t)
    (rows : Fin q → TableLogic.Row c t) (selection : Bits 2) (accept : Bool) :
    (finish c t q).eval
      (Fin.append (Fin.append (prepared e p cipher ch rows) selection) (fun _ : Fin 1 => accept)) =
      ![accept,accept && Bool.xor cipher.masked (selection 1)] := by
  let x := Fin.append (Fin.append (prepared e p cipher ch rows) selection) (fun _ : Fin 1 => accept)
  have ha : x (Fin.last (preparedWidth c t q+2)) = accept := by
    change x ((0 : Fin 1).natAdd (preparedWidth c t q+2)) = _
    simp [x]
  have hm : x ((((request c t q (maskedWire c t)).castAdd (q*t)).castAdd 2).castAdd 1) = cipher.masked := by
    simp only [x,Fin.append_left,prepared]
    exact (congrFun (input_request e p cipher ch rows) (maskedWire c t)).trans (cipher_masked cipher)
  have hv : x (((1 : Fin 2).natAdd (preparedWidth c t q)).castAdd 1) = selection 1 := by simp [x]
  change (finish c t q).eval x = _
  have h : (finish c t q).eval x = pack accept (fun _ : Fin 1 => accept && Bool.xor cipher.masked (selection 1)) := by
    simp only [finish,Circuit.eval_fanout,Circuit.eval_select]
    simp only [pack,Function.comp_def,ha]
    congr 1
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [andGate_eval,xorGate_eval,Circuit.eval_select,Function.comp_apply,ha,hm,hv]
  rw [h,pack_bool]

theorem body_encoded {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) :
    (body c t q).eval (prepared e p cipher ch rows) =
      encodeReply (TableLogic.decrypt e p ch cipher (List.ofFn rows).reverse) := by
  rw [body,Circuit.eval_comp,Circuit.eval_fanout,Circuit.eval_select,Function.comp_id,
    Circuit.eval_comp,Circuit.eval_fanout,Circuit.eval_select,Function.comp_id]
  have ha := accepted_encoded e p cipher ch rows ((lookup c t q).eval (prepared e p cipher ch rows))
  have havec : (accepted c t q).eval (Fin.append (prepared e p cipher ch rows)
      ((lookup c t q).eval (prepared e p cipher ch rows))) = fun _ : Fin 1 =>
      (e && !(p && decide (cipher = ch))) && (lookup c t q).eval (prepared e p cipher ch rows) 0 := by
    funext i
    simpa only [Fin.eq_zero i] using ha
  rw [havec,finish_encoded,lookup_encoded]
  exact finish_selected e p ch cipher (List.ofFn rows).reverse

theorem primitive_encoded_run {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t)
    (rows : Fin q → TableLogic.Row c t) (tape : Bits 1) :
    (primitive c t q).run (TableWiring.input e p cipher ch rows) tape =
      encodeReply (TableLogic.decrypt e p ch cipher (List.ofFn rows).reverse) := by
  have ht : tape = fun _ : Fin 1 => tape 0 := by funext i; congr 1; exact Fin.eq_zero i
  rw [ht]
  change (CacheCircuit.withConstants ((prepare c t q).comp (body c t q))).eval _ = _
  rw [CacheCircuit.withConstants_eval,Circuit.eval_comp,prepare_encoded,body_encoded]

theorem primitive_gates (c t q : Nat) :
    (primitive c t q).circuit.gates = 18+q*(7*c+22*t+18)+7*cipherWidth c t := by
  simp only [primitive,CacheCircuit.withConstants_gates,Circuit.gates_comp,prepare_gates,
    body,Circuit.gates_fanout,Circuit.gates_select,lookup_gates,accepted,finish,
    andGate_gates,xorGate_gates,Circuit.gates_not,gates_equalWords]
  ring

theorem primitive_law {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) :
    (primitive c t q).law (TableWiring.input e p cipher ch rows) = FiniteRealLaw.pure
      (encodeReply (TableLogic.decrypt e p ch cipher (List.ofFn rows).reverse)) := by
  apply eq_of_expect_eq
  intro test
  simp only [ClassicalOracleBackend.Primitive.law,expect_map,primitive_encoded_run,expect_const,expect_pure]

theorem primitive_run_all (c t q : Nat) (x : Bits (dataWidth c t q)) (tape : Bits 1) :
    (primitive c t q).run x tape =
      encodeReply (TableLogic.decrypt (decodeInput x).enabled (decodeInput x).phase
        (decodeInput x).challenge (decodeInput x).cipher (List.ofFn (decodeInput x).rows).reverse) := by
  have h := primitive_encoded_run (decodeInput x).enabled (decodeInput x).phase
    (decodeInput x).cipher (decodeInput x).challenge (decodeInput x).rows tape
  simpa only [input_roundtrip] using h

theorem polynomial_table_family (c t q : Nat → Nat)
    (hc : WrapperResources.PolynomiallyBounded c) (ht : WrapperResources.PolynomiallyBounded t)
    (hq : WrapperResources.PolynomiallyBounded q) :
    ClassicalOracleBackend.PolynomialFamily (fun N => primitive (c N) (t N) (q N)) := by
  open WrapperResources in
  have hwc := polynomiallyBounded_add hc (polynomiallyBounded_add ht
    (polynomiallyBounded_add (polynomiallyBounded_const 1) ht))
  open WrapperResources in
  have hwr := polynomiallyBounded_add (polynomiallyBounded_const 1)
    (polynomiallyBounded_add hc (polynomiallyBounded_add ht
      (polynomiallyBounded_add (polynomiallyBounded_const 1) (polynomiallyBounded_add ht ht))))
  open WrapperResources in
  have hi := polynomiallyBounded_add (polynomiallyBounded_const 1)
    (polynomiallyBounded_add (polynomiallyBounded_const 1)
      (polynomiallyBounded_add hwc (polynomiallyBounded_add hwc (polynomiallyBounded_mul hq hwr))))
  open WrapperResources in
  have hg := polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_const 18)
      (polynomiallyBounded_mul hq (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 7) hc)
          (polynomiallyBounded_mul (polynomiallyBounded_const 22) ht)) (polynomiallyBounded_const 18))))
    (polynomiallyBounded_mul (polynomiallyBounded_const 7) hwc)
  apply ClassicalOracleBackend.polynomialFamily_of_dimensions
  · simpa only [dataWidth,cipherWidth,rowWidth] using hi
  · exact WrapperResources.polynomiallyBounded_const 1
  · exact WrapperResources.polynomiallyBounded_const 2
  · simpa only [primitive_gates,cipherWidth] using hg

end NuSeal.NativeCCA.TableCircuit
