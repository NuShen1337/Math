import Theoretical.Witness.QuantumOracleCircuitModel
import Mathlib.Computability.Primrec.List

open scoped BigOperators

namespace NPOracle.QuantumQuery.GateCircuit

/-- Five exact elementary Hermitian-involutive gates: `X`, `Z`, `H`, `CNOT`, and
`CCNOT` (Toffoli). -/
inductive ElementaryGate where
  | x
  | z
  | h
  | cnot
  | ccnot
  deriving DecidableEq

/-- Canonical bijection identifying the elementary gate alphabet with `Fin 5`. -/
def ElementaryGate.equivFin : ElementaryGate ≃ Fin 5 where
  toFun
    | .x => 0
    | .z => 1
    | .h => 2
    | .cnot => 3
    | .ccnot => 4
  invFun i :=
    match i.val with
    | 0 => .x
    | 1 => .z
    | 2 => .h
    | 3 => .cnot
    | _ => .ccnot
  left_inv g := by cases g <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

instance : Fintype ElementaryGate := Fintype.ofEquiv (Fin 5) ElementaryGate.equivFin.symm

instance : Primcodable ElementaryGate := Primcodable.ofEquiv (Fin 5) ElementaryGate.equivFin

/-- Flip a single wire in a bit assignment. -/
def flipBit {n : Nat} (t : Fin n) (b : Bits n) : Bits n :=
  Function.update b t (!b t)

/-- Linear isometry induced by any permutation of computational-basis states. -/
noncomputable def permIsometry {B : Type} [Fintype B] (p : Equiv.Perm B) :
    EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B where
  toFun := basisPermutation p
  map_add' _ _ := by apply PiLp.ext; intro b; rfl
  map_smul' _ _ := by apply PiLp.ext; intro b; rfl
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Equiv.sum_comp p.symm fun b => ‖x b‖ ^ 2)

/-- Linear isometry induced by an involutive function on basis states. -/
noncomputable def involutiveIsometry {B : Type} [Fintype B] {f : B → B} (hf : Function.Involutive f) :
    EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B :=
  permIsometry (hf.toPerm f)

/-- Diagonal sign isometry `|b⟩ ↦ (-1)^{s b} |b⟩`. -/
noncomputable def phaseIsometry {B : Type} [Fintype B] (s : B → Bool) :
    EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B where
  toFun ψ := WithLp.toLp 2 fun b => if s b then -(ψ b) else ψ b
  map_add' x y := by
    apply PiLp.ext; intro b
    cases h : s b <;> simp [h]
    ring
  map_smul' c x := by
    apply PiLp.ext; intro b
    cases h : s b <;> simp [h]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    change ‖if s b then -(x b) else x b‖ ^ 2 = ‖x b‖ ^ 2
    split <;> simp

private def xPerm : Bits 1 → Bits 1 := flipBit 0

private theorem xPerm_involutive : Function.Involutive xPerm := by
  intro b; funext i; fin_cases i; simp [xPerm, flipBit]

private def cnotPerm : Bits 2 → Bits 2 :=
  fun b => if b 0 then flipBit 1 b else b

private theorem cnotPerm_involutive : Function.Involutive cnotPerm := by
  intro b
  dsimp [cnotPerm]
  by_cases h0 : b 0
  · simp [h0, flipBit]
  · simp [h0]

private def ccnotPerm : Bits 3 → Bits 3 :=
  fun b => if b 0 && b 1 then flipBit 2 b else b

private theorem ccnotPerm_involutive : Function.Involutive ccnotPerm := by
  intro b
  dsimp [ccnotPerm]
  by_cases h : b 0 && b 1
  · simp [h, flipBit]
  · simp [h]

private noncomputable def hadamardIsometry : State 1 →ₗᵢ[ℂ] State 1 where
  toFun ψ := WithLp.toLp 2 fun b =>
    (if b 0 then ψ (fun _ => false) - ψ (fun _ => true)
     else ψ (fun _ => false) + ψ (fun _ => true)) / (Real.sqrt 2 : ℂ)
  map_add' x y := by
    apply PiLp.ext; intro b
    cases h : b 0 <;> simp [h] <;> ring
  map_smul' c x := by
    apply PiLp.ext; intro b
    cases h : b 0 <;> simp [h] <;> ring
  norm_map' x := by
    let e : Bool ≃ Bits 1 :=
      { toFun := fun b _ => b
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun i => by fin_cases i; rfl }
    have hr : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        Real.sq_sqrt (by norm_num)]
    have hsq : ∀ v : State 1, (∑ b : Bits 1, ‖v b‖ ^ 2) =
        ‖v (fun _ => false)‖ ^ 2 + ‖v (fun _ => true)‖ ^ 2 := by
      intro v
      rw [← Equiv.sum_comp e, Fintype.sum_bool, add_comm]
      simp [e]
    have he : ‖WithLp.toLp 2 (fun b : Bits 1 =>
        (if b 0 then x (fun _ => false) - x (fun _ => true)
         else x (fun _ => false) + x (fun _ => true)) / (Real.sqrt 2 : ℂ))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hsq, hsq]
      simp only [Bool.false_eq_true, ite_false, ite_true, norm_div, div_pow, hr]
      rw [← add_div, parallelogram_law_with_norm ℂ (x (fun _ => false)) (x (fun _ => true))]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

/-- The standard exact elementary gate library `{X, Z, H, CNOT, CCNOT}`. -/
noncomputable def elementaryLib : Library ElementaryGate where
  arity
    | .x => 1
    | .z => 1
    | .h => 1
    | .cnot => 2
    | .ccnot => 3
  action
    | .x => involutiveIsometry xPerm_involutive
    | .z => phaseIsometry (fun b => b 0)
    | .h => hadamardIsometry
    | .cnot => involutiveIsometry cnotPerm_involutive
    | .ccnot => involutiveIsometry ccnotPerm_involutive

/-- Disjoint union of two gate libraries. -/
def sumLib {G₁ G₂ : Type} (lib₁ : Library G₁) (lib₂ : Library G₂) : Library (G₁ ⊕ G₂) where
  arity := Sum.elim lib₁.arity lib₂.arity
  action
    | .inl g => lib₁.action g
    | .inr g => lib₂.action g

/-- Lift a call from `lib₁` into `sumLib lib₁ lib₂`. -/
def liftLeftCall {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {n : Nat}
    (c : Call lib₁ n) : Call (sumLib lib₁ lib₂) n :=
  ⟨.inl c.gate, c.order, c.fits⟩

/-- Lift a call from `lib₂` into `sumLib lib₁ lib₂`. -/
def liftRightCall {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {n : Nat}
    (c : Call lib₂ n) : Call (sumLib lib₁ lib₂) n :=
  ⟨.inr c.gate, c.order, c.fits⟩

/-- Map a call between two libraries along an arity-preserving symbol map. -/
def mapCall {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {n : Nat}
    (f : G₁ → G₂) (hf : ∀ g, lib₂.arity (f g) = lib₁.arity g) (c : Call lib₁ n) : Call lib₂ n :=
  ⟨f c.gate, c.order, (hf c.gate).le.trans c.fits⟩

/-- Pad an `m`-bit assignment with trailing `false` bits to length `n`. -/
def padBits {m n : Nat} (b : Bits m) : Bits n :=
  fun i => if h : i.val < m then b ⟨i.val, h⟩ else false

/-- Restrict an `n`-bit assignment to its first `m` wires. -/
def restrictBits {m n : Nat} (h : m ≤ n) (b : Bits n) : Bits m :=
  fun i => b ⟨i.val, lt_of_lt_of_le i.isLt h⟩

/-- True iff all wires at index `≥ m` are `false`. -/
def CleanAbove {m n : Nat} (b : Bits n) : Prop :=
  ∀ i : Fin n, m ≤ i.val → b i = false

/-- Embed an `m`-qubit state into `n` qubits by padding fresh wires with `|0⟩`. -/
noncomputable def padState {m n : Nat} (h : m ≤ n) (ψ : State m) : State n :=
  WithLp.toLp 2 fun b =>
    if @decide (CleanAbove (m := m) b) (Classical.propDecidable _) then ψ (restrictBits h b) else 0

/-- Extend a permutation of `Fin m` to `Fin n` by fixing all wires `≥ m`. -/
def embedPerm {m n : Nat} (h : m ≤ n) (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) where
  toFun i := if hi : i.val < m then ⟨(p ⟨i.val, hi⟩).val, lt_of_lt_of_le (p _).isLt h⟩ else i
  invFun i := if hi : i.val < m then ⟨(p.symm ⟨i.val, hi⟩).val, lt_of_lt_of_le (p.symm _).isLt h⟩ else i
  left_inv i := by
    by_cases hi : i.val < m
    · simp [hi]
    · simp [hi]
  right_inv i := by
    by_cases hi : i.val < m
    · simp [hi]
    · simp [hi]

/-- Embed a gate call on `m` wires into the first `m` wires of an `n`-wire register. -/
def embedCall {G : Type} {lib : Library G} {m n : Nat} (h : m ≤ n) (c : Call lib m) : Call lib n :=
  ⟨c.gate, embedPerm h c.order, c.fits.trans h⟩

/-- Embed a sequence of gate calls on `m` wires into `n` wires. -/
def embedGates {G : Type} {lib : Library G} {m n : Nat} (h : m ≤ n)
    (gs : List (Call lib m)) : List (Call lib n) :=
  gs.map (embedCall h)

/-- Embed a query batch layout on `m` wires into `n` wires. -/
def embedLayout {m n : Nat} (h : m ≤ n) (l : OracleDiagonal.QuantumOracleCircuit.Layout m) :
    OracleDiagonal.QuantumOracleCircuit.Layout n :=
  ⟨l.width, l.addressBits, l.fits.trans h, embedPerm h l.order⟩

/-- Shift a swap list by `offset` (used when building permutations on disjoint blocks). -/
def shiftSwaps (offset : Nat) (swaps : List (Nat × Nat)) : List (Nat × Nat) :=
  swaps.map fun p => (p.1 + offset, p.2 + offset)

/-- Build a swap list of length `k` and its permutation placing `f 0, ..., f (k-1)` at
indices `start, ..., start + k - 1`, leaving indices `< start` fixed when every `f i ≥ start`. -/
def placeAux {n : Nat} : (start : Nat) → {k : Nat} → (Fin k → Fin n) →
    List (Nat × Nat) × Equiv.Perm (Fin n)
  | _, 0, _ => ([], Equiv.refl _)
  | start, _ + 1, f =>
    if h : start < n then
      let t := f 0
      let sw := Equiv.swap ⟨start, h⟩ t
      let rest := placeAux (start + 1) (fun i => sw.symm (f i.succ))
      (rest.1 ++ [(start, t.val)], rest.2.trans sw)
    else ([], Equiv.refl _)

/-- Swap list (compatible with `UniformQuantumCircuit.readOrder`) placing `f i` at `i`. -/
def placeSwaps {n k : Nat} (f : Fin k → Fin n) : List (Nat × Nat) :=
  (placeAux 0 f).1

/-- Permutation placing `f i` at `i` for injective `f : Fin k → Fin n`. -/
def placePerm {n k : Nat} (f : Fin k → Fin n) : Equiv.Perm (Fin n) :=
  (placeAux 0 f).2

/-- Swap list corresponding to placing a single list of wire indices at `0, 1, ...`. -/
def placeListSwapsAux (n start : Nat) (ts : List Nat) : List (Nat × Nat) :=
  match ts with
  | [] => []
  | t :: rest =>
    if start < n then
      let remap (x : Nat) : Nat := if x = start then t else if x = t then start else x
      placeListSwapsAux n (start + 1) (rest.map remap) ++ [(start, t)]
    else []
  termination_by ts.length

/-- Single-qubit Pauli-`X` gate on wire `t`. -/
def mkX {n : Nat} (t : Fin n) : Call elementaryLib n :=
  ⟨.x, Equiv.swap ⟨0, Nat.zero_lt_of_lt t.isLt⟩ t, Nat.zero_lt_of_lt t.isLt⟩

/-- Single-qubit Pauli-`Z` gate on wire `t`. -/
def mkZ {n : Nat} (t : Fin n) : Call elementaryLib n :=
  ⟨.z, Equiv.swap ⟨0, Nat.zero_lt_of_lt t.isLt⟩ t, Nat.zero_lt_of_lt t.isLt⟩

/-- Single-qubit Hadamard gate on wire `t`. -/
def mkH {n : Nat} (t : Fin n) : Call elementaryLib n :=
  ⟨.h, Equiv.swap ⟨0, Nat.zero_lt_of_lt t.isLt⟩ t, Nat.zero_lt_of_lt t.isLt⟩

private theorem two_le_of_ne {n : Nat} {a b : Fin n} (hab : a ≠ b) : 2 ≤ n := by
  have ha := a.isLt; have hb := b.isLt
  have hv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  omega

private theorem three_le_of_ne {n : Nat} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ n := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  omega

/-- Two-qubit `CNOT` gate with control `c` and target `t`. -/
def mkCNOT {n : Nat} (c t : Fin n) (hct : c ≠ t) : Call elementaryLib n :=
  ⟨.cnot, placePerm (fun i : Fin 2 => if i.val = 0 then c else t), two_le_of_ne hct⟩

/-- Three-qubit Toffoli (`CCNOT`) gate with controls `c₁, c₂` and target `t`. -/
def mkCCNOT {n : Nat} (c₁ c₂ t : Fin n) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    Call elementaryLib n :=
  ⟨.ccnot, placePerm (fun i : Fin 3 => if i.val = 0 then c₁ else if i.val = 1 then c₂ else t),
    three_le_of_ne h12 h1t h2t⟩

/-- `CNOT` fan-out XORing `src i` into `dst i` for each `i : Fin k`. -/
def copyRegister {n k : Nat} (src dst : Fin k → Fin n)
    (hdisj : ∀ i, src i ≠ dst i) : List (Call elementaryLib n) :=
  List.ofFn fun i : Fin k => mkCNOT (src i) (dst i) (hdisj i)

/-- Apply `X` to each `dst i` where `val i = true`. -/
def setConstBits {n k : Nat} (dst : Fin k → Fin n) (val : Bits k) : List (Call elementaryLib n) :=
  (List.finRange k).filterMap fun i => if val i then some (mkX (dst i)) else none

/-- Toggle `X` on every control wire whose target pattern bit is `false`. -/
def toggleFalse {n : Nat} (pat : List (Fin n × Bool)) : List (Call elementaryLib n) :=
  pat.filterMap fun p => if p.2 then none else some (mkX p.1)

/-- V-chain multi-controlled `X` gate flipping `t` iff all wires in `ctrls` are `true`,
using clean ancillas from `anc` (at most `ctrls.length - 2` ancillas) and restoring them
to `false`. Returns `[]` if any wire-disjointness check fails (never triggered when inputs
satisfy the validity preconditions). -/
def mcx {n : Nat} : List (Fin n) → Fin n → List (Fin n) → List (Call elementaryLib n)
  | [], t, _ => [mkX t]
  | [c], t, _ => if h : c ≠ t then [mkCNOT c t h] else []
  | [c₁, c₂], t, _ =>
    if h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then [mkCCNOT c₁ c₂ t h.1 h.2.1 h.2.2] else []
  | c₁ :: c₂ :: c₃ :: rest, t, a :: anc =>
    if h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a then
      let step := mkCCNOT c₁ c₂ a h.1 h.2.1 h.2.2
      [step] ++ mcx (a :: c₃ :: rest) t anc ++ [step]
    else []
  | _ :: _ :: _ :: _, _, [] => []

/-- Pattern-controlled `X` gate flipping `t` iff every `(c, bit) ∈ pat` satisfies `b c = bit`. -/
def patternX {n : Nat} (pat : List (Fin n × Bool)) (t : Fin n) (anc : List (Fin n)) :
    List (Call elementaryLib n) :=
  let tog := toggleFalse pat
  tog ++ mcx (pat.map Prod.fst) t anc ++ tog

/-- Reversible truth-table circuit XORing `f (b ∘ inp)` into target wire `t`, reusing clean
ancillas `anc` (requiring `inp.length - 2 ≤ anc.length`). -/
def truthTableGates {n k : Nat} (inp : Fin k → Fin n) (t : Fin n) (anc : List (Fin n))
    (f : Bits k → Bool) : List (Call elementaryLib n) :=
  (List.finRange (2 ^ k)).flatMap fun idx =>
    let x : Bits k := binaryTranscript k idx.val
    if f x then patternX (List.ofFn fun i : Fin k => (inp i, x i)) t anc else []

/-- Reversible `m`-bit lookup circuit XORing `f (b ∘ inp)` into `out`, reusing `anc`. -/
def lookupGates {n k m : Nat} (inp : Fin k → Fin n) (out : Fin m → Fin n) (anc : List (Fin n))
    (f : Bits k → Bits m) : List (Call elementaryLib n) :=
  (List.finRange m).flatMap fun j => truthTableGates inp (out j) anc (fun x => f x j)

/-- Elementary-gate circuit implementing a parallel bit-oracle batch `batchPermutation f` on
the first `wires` wires laid out by `l`, using clean ancillas `anc` (at indices `≥ wires`). -/
def batchOracleGates {wires n : Nat} (hw : wires ≤ n)
    (l : OracleDiagonal.QuantumOracleCircuit.Layout wires)
    (anc : List (Fin n)) (f : Bits l.addressBits → Bool) : List (Call elementaryLib n) :=
  let lift (i : Fin wires) : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hw⟩
  (List.finRange l.width).flatMap fun lane =>
    let inp : Fin l.addressBits → Fin n := fun j =>
      let flat := finProdFinEquiv (lane, j)
      lift (l.order ⟨flat.val, lt_of_lt_of_le flat.isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩)
    let tgt : Fin n :=
      lift (l.order ⟨l.width * l.addressBits + lane.val,
        lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) l.fits⟩)
    truthTableGates inp tgt anc f

/-- Predicate recording that a gate list uses only `X`, `H`, and `CNOT`. -/
def UsesOnlyXHCNOT {n : Nat} (gs : List (Call elementaryLib n)) : Prop :=
  ∀ c ∈ gs, c.gate = .x ∨ c.gate = .h ∨ c.gate = .cnot

/-- Predicate recording that a gate list uses only classical reversible gates `X`, `CNOT`, `CCNOT`. -/
def UsesOnlyClassical {n : Nat} (gs : List (Call elementaryLib n)) : Prop :=
  ∀ c ∈ gs, c.gate = .x ∨ c.gate = .cnot ∨ c.gate = .ccnot

end NPOracle.QuantumQuery.GateCircuit
