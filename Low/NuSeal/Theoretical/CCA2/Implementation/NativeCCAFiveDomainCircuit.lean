import Theoretical.CCA2.Implementation.NativeCCAFiveDomainWiring

set_option backward.isDefEq.respectTransparency false

/-! One actual native implementation of the four public operations and
table decryption, sharing phase, full challenge, public description and cache.
Every syntactic site has one chronological slot; decryption appends a false
slot, which is absent from both the public seed list and functional cache.
-/
namespace NuSeal.NativeCCA.FiveDomainCircuit
open NandArithmetic ClassicalOracleBackend FiniteRealLaw
open FiveDomainWiring
abbrev Bits := WordEncryption.Bits

def publicPrimitive {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : PublicOracleWiring.Domain) :=
  ReadonlyContext.primitive (PublicOracleCircuit.primitive base ell t q op) (contextWidth base ell t)

def decryptBody {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    Circuit (inputWidth base ell t q (.inr ())+1) 2 :=
  (((Circuit.select (Fin.castAdd 1)).comp (tableInput base ell t q)).fanout
    (Circuit.select (Fin.natAdd (inputWidth base ell t q (.inr ()))))).comp
      (TableCircuit.primitive (ell*c) t q).circuit

def blankRow {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    PriorityCircuit.Row ell (PublicOracleWiring.valueWidth base ell t) :=
  (false,fun _ => false,fun _ => false)

def updatedStateIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    Fin (stateWidth base ell t (q+1)) → Fin (stateWidth base ell t q+1) :=
  Fin.addCases
    (fun i => (i.castAdd (PublicOracleWiring.stateWidth base ell t q)).castAdd 1)
    (Fin.addCases
      (fun i => ((i.castAdd (q*PublicOracleWiring.rowWidth base ell t)).natAdd (contextWidth base ell t)).castAdd 1)
      (fun i => Fin.addCases
        (fun j => ((j.natAdd p).natAdd (contextWidth base ell t)).castAdd 1)
        (fun _ => Fin.last (stateWidth base ell t q))
        (CacheTransition.chronologicalIndex q (PublicOracleWiring.rowWidth base ell t) i)))

def retainState {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    Circuit (inputWidth base ell t q (.inr ())+1) (stateWidth base ell t (q+1)) :=
  ((Circuit.select (fun i => (oldStateIndex base ell t q i).castAdd 1)).fanout
    ((Gates.constant false).relabel (fun _ : Fin 1 =>
      (0 : Fin 1).natAdd (inputWidth base ell t q (.inr ()))))).mapOutput (updatedStateIndex base ell t q)

def decryptPrimitive {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    Primitive (inputWidth base ell t q (.inr ())) (2+stateWidth base ell t (q+1)) :=
  ⟨1,(decryptBody base ell t q).fanout (retainState base ell t q)⟩

def primitive {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    (op : Op) → Primitive (inputWidth base ell t q op) (replyWidth base ell t op+stateWidth base ell t (q+1))
  | .inl op => publicPrimitive base ell t q op
  | .inr _ => decryptPrimitive base ell t q

def signature {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) : EncodedOracleDAG.Signature where
  Op := Op
  finite := inferInstance
  inputArity := arity base ell t
  outputArity := replyWidth base ell t

def implementation {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    StatefulBackend.Implementation (signature base ell t) (stateWidth base ell t) :=
  fun q op => primitive base ell t q op

theorem public_run {p c ell t q : Nat} (base : Primitive (p+1) c) (op : PublicOracleWiring.Domain) (e phase : Bool)
    (challenge : TableLogic.Cipher (ell*c) t) (pub : Bits p) (seed : Bits ell) (masked : Bool)
    (rows : Fin q → PriorityCircuit.Row ell (PublicOracleWiring.valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    (primitive base ell t q (.inl op)).run
      (input base (.inl op) e (PublicOracleWiring.args op seed masked) (state base phase challenge pub rows))
      (Fin.append packet synth) =
      Fin.append (PublicOracleCircuit.projection base op masked (PublicOracleCircuit.selected base e pub seed rows packet))
        (state base phase challenge pub (CacheTransition.appendRows rows
          (e,seed,PublicOracleCircuit.selected base e pub seed rows packet))) := by
  change (ReadonlyContext.primitive (PublicOracleCircuit.primitive base ell t q op) (contextWidth base ell t)).run
    (ReadonlyContext.input e (PublicOracleWiring.args op seed masked) (context base phase challenge)
      (Fin.append pub (EncodedOracleDAG.Circuit.flattenBundle (fun i => CacheCircuit.encodeRow (rows i))))) (Fin.append packet synth) = _
  rw [ReadonlyContext.primitive_run]
  have hp := PublicOracleCircuit.primitive_run base op e pub seed masked rows packet synth
  change ReadonlyContext.output (context base phase challenge)
    ((PublicOracleCircuit.primitive base ell t q op).run (PublicOracleWiring.input base op e pub seed masked rows)
      (Fin.append packet synth)) = _
  rw [hp]
  simp only [ReadonlyContext.output,PublicOracleCircuit.output,Fin.append_left,Fin.append_right,state]

theorem decryptBody_run {p c ell t q : Nat} (base : Primitive (p+1) c) (e phase : Bool)
    (cipher challenge : TableLogic.Cipher (ell*c) t) (pub : Bits p)
    (rows : Fin q → PriorityCircuit.Row ell (PublicOracleWiring.valueWidth base ell t)) (tape : Bits 1) :
    (decryptBody base ell t q).eval (Fin.append (input base (.inr ()) e (TableLogic.encodeCipher cipher)
      (state base phase challenge pub rows)) tape) =
      TableLogic.encodeReply (TableLogic.decrypt e phase challenge cipher
        (List.ofFn (fun i => CachedRowFactory.tableRow base (rows i).1 (rows i).2.2)).reverse) := by
  rw [decryptBody,Circuit.eval_comp,Circuit.eval_fanout,Circuit.eval_comp,Circuit.eval_select]
  have hx : Fin.append (input base (.inr ()) e (TableLogic.encodeCipher cipher) (state base phase challenge pub rows)) tape ∘
      Fin.castAdd 1 = input base (.inr ()) e (TableLogic.encodeCipher cipher) (state base phase challenge pub rows) := by funext i; simp
  have ht : Fin.append (input base (.inr ()) e (TableLogic.encodeCipher cipher) (state base phase challenge pub rows)) tape ∘
      Fin.natAdd (inputWidth base ell t q (.inr ())) = tape := by funext i; simp
  rw [hx,tableInput_eval,Circuit.eval_select,ht]
  exact TableCircuit.primitive_encoded_run e phase cipher challenge _ tape

theorem retainState_run {p c ell t q : Nat} (base : Primitive (p+1) c) (e phase : Bool)
    (cipher challenge : TableLogic.Cipher (ell*c) t) (pub : Bits p)
    (rows : Fin q → PriorityCircuit.Row ell (PublicOracleWiring.valueWidth base ell t)) (tape : Bits 1) :
    (retainState base ell t q).eval (Fin.append (input base (.inr ()) e (TableLogic.encodeCipher cipher)
      (state base phase challenge pub rows)) tape) =
      state base phase challenge pub (CacheTransition.appendRows rows (blankRow base ell t)) := by
  have hs : Fin.append (input base (.inr ()) e (TableLogic.encodeCipher cipher) (state base phase challenge pub rows)) tape ∘
      (fun i => (oldStateIndex base ell t q i).castAdd 1) = state base phase challenge pub rows := by
    funext i
    simp [input,oldStateIndex,arity]
  have hz : ((Gates.constant false).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd (inputWidth base ell t q (.inr ())))).eval
      (Fin.append (input base (.inr ()) e (TableLogic.encodeCipher cipher) (state base phase challenge pub rows)) tape) =
      fun _ : Fin 1 => false := by funext i; simp
  rw [retainState,Circuit.eval_mapOutput,Circuit.eval_fanout,Circuit.eval_select,hs,hz]
  have hb : CacheCircuit.encodeRow (blankRow base ell t) = fun _ => false := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [CacheCircuit.encodeRow,blankRow]
    · simp [CacheCircuit.encodeRow,blankRow]
  have hc := CacheTransition.chronological_flatten (fun i => CacheCircuit.encodeRow (rows i))
    (CacheCircuit.encodeRow (blankRow base ell t))
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [updatedStateIndex,state]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [updatedStateIndex,state]
    · have he : (fun i => CacheCircuit.encodeRow (CacheTransition.appendRows rows (blankRow base ell t) i)) =
          Fin.lastCases (CacheCircuit.encodeRow (blankRow base ell t)) (fun i => CacheCircuit.encodeRow (rows i)) := by
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [CacheTransition.appendRows]
      simp only [state,Function.comp_apply,Fin.append_right,he]
      rw [← hc,hb]
      simp only [updatedStateIndex,Function.comp_apply,Fin.addCases_right]
      generalize hj : CacheTransition.chronologicalIndex q (PublicOracleWiring.rowWidth base ell t) j = index
      refine Fin.addCases (fun k => ?_) (fun k => ?_) index
      · simp
      · simp only [Fin.addCases_right,Fin.append_right]
        change Fin.append (state base phase challenge pub rows) (fun _ : Fin 1 => false)
          ((0 : Fin 1).natAdd (stateWidth base ell t q)) = false
        rw [Fin.append_right]

theorem decrypt_run {p c ell t q : Nat} (base : Primitive (p+1) c) (e phase : Bool)
    (cipher challenge : TableLogic.Cipher (ell*c) t) (pub : Bits p)
    (rows : Fin q → PriorityCircuit.Row ell (PublicOracleWiring.valueWidth base ell t)) (tape : Bits 1) :
    (primitive base ell t q (.inr ())).run (input base (.inr ()) e (TableLogic.encodeCipher cipher)
      (state base phase challenge pub rows)) tape =
      Fin.append (TableLogic.encodeReply (TableLogic.decrypt e phase challenge cipher
        (List.ofFn (fun i => CachedRowFactory.tableRow base (rows i).1 (rows i).2.2)).reverse))
        (state base phase challenge pub (CacheTransition.appendRows rows (blankRow base ell t))) := by
  simp only [primitive,decryptPrimitive,Primitive.run,Circuit.eval_fanout,decryptBody_run,retainState_run]

theorem public_gates {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : PublicOracleWiring.Domain) :
    (primitive base ell t q (.inl op)).circuit.gates =
      (PublicOracleCircuit.primitive base ell t q op).circuit.gates := by
  exact ReadonlyContext.primitive_gates _

theorem decrypt_gates {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    (primitive base ell t q (.inr ())).circuit.gates =
      21+q*(7*(ell*c)+22*t+18)+7*TableLogic.cipherWidth (ell*c) t := by
  simp [primitive,decryptPrimitive,decryptBody,retainState,tableInput_gates,
    TableCircuit.primitive_gates,Gates.constantCost]
  ring

theorem public_law {p c ell t q : Nat} (base : Primitive (p+1) c) (op : PublicOracleWiring.Domain) (e phase : Bool)
    (challenge : TableLogic.Cipher (ell*c) t) (pub : Bits p) (seed : Bits ell) (masked : Bool)
    (rows : Fin q → PriorityCircuit.Row ell (PublicOracleWiring.valueWidth base ell t)) :
    (primitive base ell t q (.inl op)).law
      (input base (.inl op) e (PublicOracleWiring.args op seed masked) (state base phase challenge pub rows)) =
      (uniform (Bits (CachedRowFactory.bundleWidth base ell t))).map (fun packet =>
        Fin.append (PublicOracleCircuit.projection base op masked (PublicOracleCircuit.selected base e pub seed rows packet))
          (state base phase challenge pub (CacheTransition.appendRows rows
            (e,seed,PublicOracleCircuit.selected base e pub seed rows packet)))) := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,expect_map]
  change (uniform (Bits (CachedRowFactory.bundleWidth base ell t+1))).expect
    (fun tape => test ((primitive base ell t q (.inl op)).run
      (input base (.inl op) e (PublicOracleWiring.args op seed masked) (state base phase challenge pub rows)) tape)) = _
  rw [expect_uniform_append]
  simp only [public_run,expect_const]

theorem decrypt_law {p c ell t q : Nat} (base : Primitive (p+1) c) (e phase : Bool)
    (cipher challenge : TableLogic.Cipher (ell*c) t) (pub : Bits p)
    (rows : Fin q → PriorityCircuit.Row ell (PublicOracleWiring.valueWidth base ell t)) :
    (primitive base ell t q (.inr ())).law (input base (.inr ()) e (TableLogic.encodeCipher cipher)
      (state base phase challenge pub rows)) = FiniteRealLaw.pure
      (Fin.append (TableLogic.encodeReply (TableLogic.decrypt e phase challenge cipher
        (List.ofFn (fun i => CachedRowFactory.tableRow base (rows i).1 (rows i).2.2)).reverse))
        (state base phase challenge pub (CacheTransition.appendRows rows (blankRow base ell t)))) := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,expect_map,decrypt_run,expect_const,expect_pure]

theorem blank_invisible {p c ell t q : Nat} (base : Primitive (p+1) c)
    (rows : Fin q → PriorityCircuit.Row ell (PublicOracleWiring.valueWidth base ell t)) :
    CacheHistory.visible (List.ofFn (CacheTransition.appendRows rows (blankRow base ell t))).reverse =
      CacheHistory.visible (List.ofFn rows).reverse := by
  have hr : (List.ofFn (CacheTransition.appendRows rows (blankRow base ell t))).reverse =
      blankRow base ell t::(List.ofFn rows).reverse := by
    rw [List.ofFn_succ_last,List.reverse_append]
    simp [CacheTransition.appendRows]
  rw [hr]
  simp [CacheHistory.visible,blankRow]

theorem blank_valid {p c ell t q : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (rows : Fin q → PriorityCircuit.Row ell (PublicOracleWiring.valueWidth base ell t))
    (hrows : PublicOracleRefinement.ValidRows base pub rows) :
    PublicOracleRefinement.ValidRows base pub (CacheTransition.appendRows rows (blankRow base ell t)) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [CacheTransition.appendRows,blankRow]
  · simpa only [CacheTransition.appendRows,Fin.lastCases_castSucc] using hrows j

end NuSeal.NativeCCA.FiveDomainCircuit
