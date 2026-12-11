import Theoretical.Circuits.InnerMatrixEncryptionCircuitInputs

set_option backward.isDefEq.respectTransparency false

/-!
# The original modular inner-encryption formula as an ordinary-input NAND DAG

One graph is fixed only by Config. All A,a_L,G,t_G coefficients, random masks,
error residues and the message remain dynamic ordinary input. Its physical
output is exactly the existing canonical bq-bit ciphertext payload codec.
-/
noncomputable section
namespace NuSeal.InnerMatrixEncryptionCircuit
open NandArithmetic CompilerCompCircuit InnerMatrixScheme Matrix
open scoped BigOperators

inductive Atom (c : Config) where
  | field : Field c → Atom c
  | fixed : Nat → Atom c
  | message : Atom c

abbrev Term (c : Config) := Atom c × Atom c

def Atom.circuit {c : Config} : Atom c → Circuit (inputLength c+2) (c.bq+1)
  | .field f => fieldWord c f
  | .fixed v => fixedWord c v
  | .message => messageWord c

def Atom.value {c : Config} (v : Field c → ZMod c.q) (b : Bool) : Atom c → ZMod c.q
  | .field f => v f
  | .fixed n => (n : ZMod c.q)
  | .message => bitScalar c b

@[simp] theorem Atom.circuit_cast {c : Config} (hc : c.Fits) (a : Atom c)
    (x : Fin (inputLength c) → Bool) :
    (wordValue (a.circuit.eval (KESelectorCircuit.pinned x)) : ZMod c.q) =
      a.value (inputValue c x) (x (messageWire c)) := by
  cases a <;> simp [Atom.circuit, Atom.value, hc]

theorem Atom.gates_le {c : Config} (a : Atom c) : a.circuit.gates ≤ 1 := by
  cases a <;> simp [Atom.circuit]

def termsA (c : Config) (j : Fin c.m) : List (Term c) :=
  List.ofFn (fun i : Fin c.n => (.field (aField c i j), .field (raField c i))) ++
    [(.field (rwField c), .fixed 1), (.field (eaField c j), .fixed 1)]

def termsG (c : Config) (j : Fin c.k) : List (Term c) :=
  List.ofFn (fun i : Fin c.n => (.field (gField c i j), .field (rgField c i))) ++
    [(.field (egField c j), .fixed 1)]

def terms2 (c : Config) : List (Term c) :=
  List.ofFn (fun i : Fin c.n => (.field (alField c i), .field (raField c i))) ++
  List.ofFn (fun i : Fin c.n => (.field (tgField c i), .field (rgField c i))) ++
    [(.fixed c.h, .field (rwField c)), (.field (e0Field c), .fixed 1),
      (.fixed c.delta, .message)]

def cipherTerms (c : Config) : Fin (c.m+c.k+1) → List (Term c) :=
  Fin.lastCases (terms2 c) (Fin.addCases (termsA c) (termsG c))

def termsValue (c : Config) (v : Field c → ZMod c.q) (b : Bool) (ts : List (Term c)) : ZMod c.q :=
  (ts.map (fun p => p.1.value v b * p.2.value v b)).sum

theorem termsA_value (c : Config) (v : Field c → ZMod c.q) (b : Bool) (j : Fin c.m) :
    termsValue c v b (termsA c j) =
      (encrypt c (decodePublicKey c v) b (decodeRandomness c v)).1.1 j := by
  simp [termsValue, termsA, Atom.value, List.map_ofFn, List.sum_ofFn,
    encrypt, decodePublicKey, decodeRandomness, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  ring

theorem termsG_value (c : Config) (v : Field c → ZMod c.q) (b : Bool) (j : Fin c.k) :
    termsValue c v b (termsG c j) =
      (encrypt c (decodePublicKey c v) b (decodeRandomness c v)).1.2 j := by
  simp [termsValue, termsG, Atom.value, List.map_ofFn, List.sum_ofFn,
    encrypt, decodePublicKey, decodeRandomness, Matrix.mulVec, Matrix.transpose_apply, dotProduct]

theorem terms2_value (c : Config) (v : Field c → ZMod c.q) (b : Bool) :
    termsValue c v b (terms2 c) =
      (encrypt c (decodePublicKey c v) b (decodeRandomness c v)).2 := by
  simp [termsValue, terms2, Atom.value, List.map_ofFn, List.sum_ofFn,
    encrypt, decodePublicKey, decodeRandomness, dotProduct]
  ring

theorem cipherTerms_value (c : Config) (v : Field c → ZMod c.q) (b : Bool)
    (j : Fin (c.m+c.k+1)) :
    termsValue c v b (cipherTerms c j) =
      ciphertextFields c (encrypt c (decodePublicKey c v) b (decodeRandomness c v)) j := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simpa only [cipherTerms, ciphertextFields, Fin.lastCases_last] using terms2_value c v b
  · refine Fin.addCases (fun a => ?_) (fun g => ?_) k
    · simpa only [cipherTerms, ciphertextFields, Fin.lastCases_castSucc, Fin.addCases_left] using termsA_value c v b a
    · simpa only [cipherTerms, ciphertextFields, Fin.lastCases_castSucc, Fin.addCases_right] using termsG_value c v b g

theorem cipherTerms_length (c : Config) (j : Fin (c.m+c.k+1)) :
    (cipherTerms c j).length ≤ 2*c.n+3 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [cipherTerms, terms2]
    omega
  · refine Fin.addCases (fun a => ?_) (fun g => ?_) k
    · simp only [cipherTerms, Fin.lastCases_castSucc, Fin.addCases_left, termsA,
        List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
      omega
    · simp only [cipherTerms, Fin.lastCases_castSucc, Fin.addCases_right, termsG,
        List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
      omega

def cipherWord (c : Config) (j : Fin (c.m+c.k+1)) : Circuit (inputLength c+2) (c.bq+1) :=
  dotCircuit (KESelectorCircuit.zero (inputLength c)) (KESelectorCircuit.one (inputLength c))
    c.bq c.q ((cipherTerms c j).map (fun p => (p.1.circuit, p.2.circuit)))

theorem cipherWord_eval (c : Config) (hc : c.Fits) (j : Fin (c.m+c.k+1))
    (x : Fin (inputLength c) → Bool) :
    (cipherWord c j).eval (KESelectorCircuit.pinned x) =
      KEStatementEncoding.encodeNat (c.bq+1)
        (ciphertextFields c
          (encrypt c (decodePublicKey c (inputValue c x)) (x (messageWire c))
            (decodeRandomness c (inputValue c x))) j).val := by
  rw [cipherWord, dotCircuit_eval _ _ _ _ _ _
    (KESelectorCircuit.pinned_zero x) (KESelectorCircuit.pinned_one x) c.q_pos hc]
  rw [← cipherTerms_value]
  simp [dotValue, termsValue, List.map_map, Function.comp_def, Atom.circuit_cast hc]

def wordGateBound (c : Config) : Nat := (2*c.n+3)*(affineGateBound c.bq+2)

theorem cipherWord_gates_le (c : Config) (j : Fin (c.m+c.k+1)) :
    (cipherWord c j).gates ≤ wordGateBound c := by
  have h := dotCircuit_gates_le (KESelectorCircuit.zero (inputLength c))
    (KESelectorCircuit.one (inputLength c)) c.bq c.q
    ((cipherTerms c j).map (fun p => (p.1.circuit, p.2.circuit))) 2 (by
      intro p hp
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact (Nat.add_le_add a.1.gates_le a.2.gates_le))
  simp only [List.length_map] at h
  exact h.trans (Nat.mul_le_mul_right _ (cipherTerms_length c j))

/-- Seed constants from the ordinary message bit, which is unrestricted. -/
def encryptionCircuit (c : Config) : Circuit (inputLength c) c.payloadLength :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants (messageWire c))).comp
    (Circuit.bundle (fun p : Fin c.payloadLength =>
      (cipherWord c (finProdFinEquiv.symm p).1).mapOutput
        (fun _ : Fin 1 => (finProdFinEquiv.symm p).2.castSucc)))

/-- Exact all-bit-pattern semantics, with the original output serializer. -/
theorem encryptionCircuit_eval (c : Config) (hc : c.Fits) (x : Fin (inputLength c) → Bool) :
    (encryptionCircuit c).eval x = encodePayload c
      (encrypt c (decodePublicKey c (inputValue c x)) (x (messageWire c))
        (decodeRandomness c (inputValue c x))) := by
  funext p
  simp only [encryptionCircuit, Circuit.eval_comp, Circuit.eval_fanout,
    Circuit.eval_select, Function.comp_id, KESelectorCircuit.constants_eval]
  change ((Circuit.bundle _).eval (KESelectorCircuit.pinned x)) p = _
  rw [Circuit.eval_bundle, Circuit.eval_mapOutput, cipherWord_eval c hc]
  simp [Function.comp_apply, encodePayload, KEStatementEncoding.encodeNat,
    BitVec.getLsbD_ofNat]
  have hw : 0 < c.bq := by simp [Config.bq]
  have hm := Nat.mod_lt p.val hw
  simp [hm, Nat.le_of_lt hm]

/-- The same single graph handles every public key and every arithmetic input. -/
theorem encryptionCircuit_original (c : Config) (hc : c.Fits) (pk : PublicKey c)
    (b : Bool) (r : Randomness c) :
    (encryptionCircuit c).eval (encodeInput c (inputFields c pk r) b) =
      encodePayload c (encrypt c pk b r) := by
  rw [encryptionCircuit_eval c hc]
  have he : inputValue c (encodeInput c (inputFields c pk r) b) = inputFields c pk r :=
    funext (inputValue_encode c hc _ b)
  rw [he, encodeInput_message, encrypt_decode_inputFields]

def gateBound (c : Config) : Nat := 3 + c.payloadLength*wordGateBound c

theorem encryptionCircuit_gates_le (c : Config) : (encryptionCircuit c).gates ≤ gateBound c := by
  simp only [encryptionCircuit, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_select, KESelectorCircuit.constants_gates, Nat.zero_add,
    Circuit.gates_bundle, Circuit.gates_mapOutput, gateBound]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _p : Fin c.payloadLength, wordGateBound c :=
      Finset.sum_le_sum (fun p _ => cipherWord_gates_le c _)
    _ = _ := by simp

end NuSeal.InnerMatrixEncryptionCircuit
