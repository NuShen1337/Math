import Theoretical.Source.SourceEncoding
import Theoretical.Compiler.CompilerDescription

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# The integer witness relation for KE (§6.1)

A witness is a flat, row-major sign/magnitude encoding of every scalar compiler
coefficient, followed by one guard bit. The checker below is executable for a
supplied finite integer matrix, target, modulus, and radius. Its matrix equation
is the actual arbitrary `G z = t (mod q)` relation, not the source core relation.

The generated instance uses the compiler's explicit row/column layouts and its
actual parsed public tape. Soundness applies to every accepted witness, not only
to encodings returned by the forward algorithm. The public statement is typed:
serialization of ξ, validation of its raw fields, and its κ-bit zero padding are
separate future interfaces. No raw-statement or circuit-size claim is made here.
-/
namespace NuSeal.KEWitnessEncoding

open scoped BigOperators
open Compiler

/-- A typed public statement. Its dimensions are enforced by its matrix types. -/
structure Statement (rows coefficients : Nat) where
  q : Nat
  radius : Nat
  matrix : Matrix (Fin rows) (Fin coefficients) Int
  target : Fin rows → Int

/-- The exact unreduced squared Euclidean norm, visiting every scalar entry. -/
def normSq {k : Nat} (z : Fin k → Int) : Int := ∑ i, z i ^ 2

/-- The integer relation of §6.1, with no source-core equations substituted. -/
def ScalarRelation {rows k : Nat} (ξ : Statement rows k) (z : Fin k → Int) : Prop :=
  (∀ i, Int.ModEq (ξ.q : Int) (ξ.matrix.mulVec z i) (ξ.target i)) ∧
    normSq z ≤ (ξ.radius : Int) ^ 2

instance {rows k : Nat} (ξ : Statement rows k) (z : Fin k → Int) :
    Decidable (ScalarRelation ξ z) := by
  unfold ScalarRelation
  infer_instance

/-- The source coefficient codec is reused with one degree per flat coordinate. -/
def payloadLength (k B : Nat) : Nat := SourceEncoding.bitLength k 1 B
def witnessLength (k B : Nat) : Nat := payloadLength k B + 1
abbrev Witness (k B : Nat) := Fin (witnessLength k B) → Bool

/-- The public length has exactly one sign bit and b magnitude bits per entry. -/
theorem witnessLength_eq (k B : Nat) :
    witnessLength k B = k * (1 + Nat.clog 2 (B + 1)) + 1 := by
  simp [witnessLength, payloadLength, SourceEncoding.bitLength,
    SourceEncoding.magnitudeWidth, Nat.add_comm]

/-- Explicit conversion from outer-OT Boolean slots to the shared binary codec. -/
def payload {k B : Nat} (ω : Witness k B) :
    BinaryWord (SourceEncoding.bitLength k 1 B) :=
  fun i => SourceEncoding.boolToBit (ω i.castSucc)

def guard {k B : Nat} (ω : Witness k B) : Bool := ω (Fin.last (payloadLength k B))

def encode {k : Nat} (B : Nat) (z : Fin k → Int) : Witness k B :=
  Fin.lastCases true (fun i => SourceEncoding.bitToBool
    (SourceEncoding.encode B (fun j (_ : Fin 1) => z j) i))

def decode {k : Nat} (B : Nat) (ω : Witness k B) : Fin k → Int :=
  fun i => SourceEncoding.decode B (payload ω) i 0

def Canonical {k B : Nat} (ω : Witness k B) : Prop := SourceEncoding.Canonical B (payload ω)

instance {k B : Nat} (ω : Witness k B) : Decidable (Canonical ω) := by
  unfold Canonical
  infer_instance

/-- The coefficient block at flat scalar index i, before the trailing guard. -/
def coefficientBits {k B : Nat} (ω : Witness k B) (i : Fin k) :
    Fin (SourceEncoding.magnitudeWidth B + 1) → ZMod 2 :=
  SourceEncoding.coefficientBits (payload ω) i 0

/-- Sign/magnitude arithmetic computes exactly the norm of all decoded integers. -/
def magnitudeNormSq {k B : Nat} (ω : Witness k B) : Int :=
  ∑ i, (SourceEncoding.magnitude (coefficientBits ω i) : Int) ^ 2

@[simp] theorem guard_encode {k : Nat} (B : Nat) (z : Fin k → Int) :
    guard (encode B z) = true := by
  simp [guard, encode]

@[simp] theorem payload_encode {k : Nat} (B : Nat) (z : Fin k → Int) :
    payload (encode B z) = SourceEncoding.encode B (fun i (_ : Fin 1) => z i) := by
  funext i
  simp [payload, encode]

@[simp] theorem coefficientBits_encode {k : Nat} (B : Nat) (z : Fin k → Int) (i : Fin k) :
    coefficientBits (encode B z) i =
      SourceEncoding.encodeCoefficient (SourceEncoding.magnitudeWidth B) (z i) := by
  simp [coefficientBits]

/-- Exact physical index: coordinate i's sign/magnitude bit j is i*(b+1)+j. -/
theorem coefficientBitIndex_val {k B : Nat} (i : Fin k)
    (j : Fin (SourceEncoding.magnitudeWidth B + 1)) :
    (SourceEncoding.coefficientBitIndex i (0 : Fin 1) j).val =
      i.val * (SourceEncoding.magnitudeWidth B + 1) + j.val := by
  simp [SourceEncoding.coefficientBitIndex_val]

@[simp] theorem decode_encode {k : Nat} (B : Nat) (z : Fin k → Int)
    (hz : ∀ i, (z i).natAbs ≤ B) : decode B (encode B z) = z := by
  funext i
  simp only [decode, payload_encode]
  rw [SourceEncoding.decode_encode B _ (fun i _ => hz i)]

theorem encode_canonical {k : Nat} (B : Nat) (z : Fin k → Int)
    (hz : ∀ i, (z i).natAbs ≤ B) : Canonical (encode B z) := by
  unfold Canonical
  rw [payload_encode]
  exact SourceEncoding.encode_canonical B _ (fun i _ => hz i)

theorem decoded_norm {k : Nat} (B : Nat) (ω : Witness k B) :
    normSq (decode B ω) = magnitudeNormSq ω := by
  unfold normSq magnitudeNormSq decode SourceEncoding.decode coefficientBits
  apply Finset.sum_congr rfl
  intro i _
  unfold SourceEncoding.decodeCoefficient
  split <;> simp

/-- Canonical accepted payloads have no alternative negative-zero representation. -/
theorem encode_decode {k B : Nat} (ω : Witness k B)
    (hguard : guard ω = true) (hcanonical : Canonical ω) : encode B (decode B ω) = ω := by
  have hdecode : (fun i (_ : Fin 1) => decode B ω i) =
      SourceEncoding.decode B (payload ω) := by
    funext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  have hp : SourceEncoding.encode B (fun i (_ : Fin 1) => decode B ω i) = payload ω := by
    rw [hdecode]
    exact SourceEncoding.encode_decode B _ hcanonical
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [guard] using (guard_encode B (decode B ω)).trans hguard.symm
  · simp only [encode, Fin.lastCases_castSucc, hp, payload,
      SourceEncoding.bitToBool_boolToBit]

/-- All finite loops and integer computations are executable for supplied ξ. -/
def R_KE {rows k : Nat} (ξ : Statement rows k) (ω : Witness k ξ.radius) : Bool :=
  decide (guard ω = true ∧ Canonical ω ∧
    (∀ i, Int.ModEq (ξ.q : Int) (ξ.matrix.mulVec (decode ξ.radius ω) i) (ξ.target i)) ∧
      magnitudeNormSq ω ≤ (ξ.radius : Int) ^ 2)

theorem R_KE_iff {rows k : Nat} (ξ : Statement rows k) (ω : Witness k ξ.radius) :
    R_KE ξ ω = true ↔ guard ω = true ∧ Canonical ω ∧ ScalarRelation ξ (decode ξ.radius ω) := by
  simp only [R_KE, decide_eq_true_eq, ScalarRelation, decoded_norm]

theorem R_KE_sound {rows k : Nat} (ξ : Statement rows k) (ω : Witness k ξ.radius)
    (hω : R_KE ξ ω = true) : ScalarRelation ξ (decode ξ.radius ω) :=
  ((R_KE_iff ξ ω).mp hω).2.2

/-- The global norm bound entails the per-coordinate bound needed by the codec. -/
theorem scalar_coordinate_bound {rows k : Nat} (ξ : Statement rows k) (z : Fin k → Int)
    (hz : ScalarRelation ξ z) : ∀ i, (z i).natAbs ≤ ξ.radius := by
  have hn : RingEncoding.vectorNormSq (fun i (_ : Fin 1) => z i) ≤ (ξ.radius : Int) ^ 2 := by
    simpa [RingEncoding.vectorNormSq, coeffNormSq, normSq] using hz.2
  intro i
  have hi := RingEncoding.vector_coordinate_abs_le (fun i (_ : Fin 1) => z i)
    ξ.radius (Int.natCast_nonneg _) hn i 0
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi

theorem R_KE_complete {rows k : Nat} (ξ : Statement rows k) (z : Fin k → Int)
    (hz : ScalarRelation ξ z) : R_KE ξ (encode ξ.radius z) = true := by
  have hb := scalar_coordinate_bound ξ z hz
  apply (R_KE_iff ξ _).mpr
  exact ⟨guard_encode _ _, encode_canonical _ _ hb, by simpa only [decode_encode _ _ hb] using hz⟩

theorem accepted_reencode {rows k : Nat} (ξ : Statement rows k) (ω : Witness k ξ.radius)
    (hω : R_KE ξ ω = true) : encode ξ.radius (decode ξ.radius ω) = ω :=
  encode_decode ω ((R_KE_iff ξ ω).mp hω).1 ((R_KE_iff ξ ω).mp hω).2.1

/-- Every guard-zero string is rejected, regardless of its other bits. -/
theorem R_KE_reject_guard_zero {rows k : Nat} (ξ : Statement rows k)
    (ω : Witness k ξ.radius) (hg : guard ω = false) : R_KE ξ ω = false := by
  apply Bool.eq_false_iff.mpr
  intro hω
  have ht := ((R_KE_iff ξ ω).mp hω).1
  rw [hg] at ht
  contradiction

theorem R_KE_reject_negative_zero {rows k : Nat} (ξ : Statement rows k)
    (ω : Witness k ξ.radius) (i : Fin k)
    (hs : SourceEncoding.sign (coefficientBits ω i) = true)
    (hz : SourceEncoding.magnitude (coefficientBits ω i) = 0) : R_KE ξ ω = false := by
  apply Bool.eq_false_iff.mpr
  intro hω
  exact (((R_KE_iff ξ ω).mp hω).2.1 i 0).2 hs hz

theorem R_KE_reject_large_magnitude {rows k : Nat} (ξ : Statement rows k)
    (ω : Witness k ξ.radius) (i : Fin k)
    (hB : ξ.radius < SourceEncoding.magnitude (coefficientBits ω i)) : R_KE ξ ω = false := by
  apply Bool.eq_false_iff.mpr
  intro hω
  exact Nat.not_le_of_lt hB (((R_KE_iff ξ ω).mp hω).2.1 i 0).1

theorem R_KE_exists_iff {rows k : Nat} (ξ : Statement rows k) :
    (∃ ω : Witness k ξ.radius, R_KE ξ ω = true) ↔ ∃ z, ScalarRelation ξ z := by
  exact ⟨fun ⟨ω, hω⟩ => ⟨decode ξ.radius ω, R_KE_sound ξ ω hω⟩,
    fun ⟨z, hz⟩ => ⟨encode ξ.radius z, R_KE_complete ξ z hz⟩⟩

/-! ## Connection to the generated compiler on the actual public tape -/

/-- The compiler's explicit row ordering, followed by coefficient degree. -/
noncomputable def scalarRowLayout {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    (p.GeneratedRow N × Fin 256) ≃ Fin (p.compilerParameters N).n :=
  ((Equiv.prodCongr (p.generatedRowLayout N) (Equiv.refl (Fin 256))).trans
    finProdFinEquiv).trans (finCongr (by
      rw [Nat.mul_comm, ← parameter_dimension_identity]))

/-- The compiler's explicit column ordering, followed by coefficient degree. -/
noncomputable def scalarColumnLayout {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    (p.GeneratedColumn N × Fin 256) ≃ Fin (p.compilerParameters N).coefficientCount :=
  ((Equiv.prodCongr (p.generatedColumnLayout N) (Equiv.refl (Fin 256))).trans
    finProdFinEquiv).trans (finCongr (Nat.mul_comm _ _))

/-- This only reindexes actual scalar integers; it neither reduces nor omits them. -/
noncomputable def flattenAnswer {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (z : p.ScalarAnswer N) : Fin (p.compilerParameters N).coefficientCount → Int :=
  fun i => z ((scalarColumnLayout p N).symm i)

noncomputable def unflattenAnswer {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (z : Fin (p.compilerParameters N).coefficientCount → Int) : p.ScalarAnswer N :=
  fun i => z (scalarColumnLayout p N i)

@[simp] theorem unflatten_flatten {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (z : p.ScalarAnswer N) : unflattenAnswer p N (flattenAnswer p N z) = z := by
  funext i
  simp [unflattenAnswer, flattenAnswer]

@[simp] theorem flatten_unflatten {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (z : Fin (p.compilerParameters N).coefficientCount → Int) :
    flattenAnswer p N (unflattenAnswer p N z) = z := by
  funext i
  simp [unflattenAnswer, flattenAnswer]

/-- Every original signed coefficient is counted exactly once in the norm. -/
theorem flattenAnswer_normSq {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (z : p.ScalarAnswer N) : normSq (flattenAnswer p N z) = ∑ i, z i ^ 2 := by
  exact (scalarColumnLayout p N).symm.sum_comp (fun i => z i ^ 2)

theorem unflattenAnswer_normSq {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (z : Fin (p.compilerParameters N).coefficientCount → Int) :
    (∑ i, unflattenAnswer p N z i ^ 2) = normSq z := by
  exact (scalarColumnLayout p N).sum_comp (fun i => z i ^ 2)

/-- Typed ξ contains exactly the generated G, t, q and B_G, on the given tape. -/
noncomputable def compilerStatement {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) :
    Statement (p.compilerParameters N).n (p.compilerParameters N).coefficientCount where
  q := (p.compilerParameters N).q
  radius := (p.compilerParameters N).radius
  matrix := fun i j => p.RawScalarMatrix N bits
    ((scalarRowLayout p N).symm i) ((scalarColumnLayout p N).symm j)
  target := fun i => p.RawScalarTarget N bits ((scalarRowLayout p N).symm i)

/-- The scalar matrix computation commutes with the explicit index layout. -/
theorem compilerStatement_mulVec {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) (z : Fin (p.compilerParameters N).coefficientCount → Int)
    (i : p.GeneratedRow N × Fin 256) :
    (compilerStatement p N bits).matrix.mulVec z (scalarRowLayout p N i) =
      (p.RawScalarMatrix N bits).mulVec (unflattenAnswer p N z) i := by
  simp only [compilerStatement, Matrix.mulVec, dotProduct, Equiv.symm_apply_apply]
  apply Fintype.sum_equiv (scalarColumnLayout p N).symm
  intro j
  simp [unflattenAnswer]

/-- Exact equivalence to the compiler's all-coefficient scalar relation. -/
theorem compilerStatement_relation_iff {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) (z : Fin (p.compilerParameters N).coefficientCount → Int) :
    ScalarRelation (compilerStatement p N bits) z ↔
      p.RawScalarComp N bits (unflattenAnswer p N z) := by
  constructor
  · rintro ⟨heq, hnorm⟩
    constructor
    · intro i
      have hi := heq (scalarRowLayout p N i)
      rw [compilerStatement_mulVec] at hi
      simpa only [compilerStatement, Equiv.symm_apply_apply] using hi
    · rw [unflattenAnswer_normSq]
      exact hnorm
  · rintro ⟨heq, hnorm⟩
    constructor
    · intro i
      obtain ⟨j, rfl⟩ := (scalarRowLayout p N).surjective i
      rw [compilerStatement_mulVec]
      simpa only [compilerStatement, Equiv.symm_apply_apply] using heq j
    · rw [unflattenAnswer_normSq] at hnorm
      exact hnorm

theorem compilerStatement_flatten_relation_iff {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) (z : p.ScalarAnswer N) :
    ScalarRelation (compilerStatement p N bits) (flattenAnswer p N z) ↔
      p.RawScalarComp N bits z := by
  rw [compilerStatement_relation_iff, unflatten_flatten]

/-- Public statement for the fixed descriptor evaluator, without raw ξ bytes. -/
noncomputable def generatedStatement {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) :
    Statement ((g.pinned code).compilerParameters N).n
      ((g.pinned code).compilerParameters N).coefficientCount :=
  compilerStatement (g.pinned code) N bits

/-- The generated witness lives in the outer-OT's exact Boolean slot space. -/
noncomputable def generatedWitnessLength {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) : Nat :=
  witnessLength ((g.pinned code).compilerParameters N).coefficientCount
    ((g.pinned code).compilerParameters N).radius

abbrev GeneratedWitness {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) := Fin (generatedWitnessLength g code N) → Bool

/-- k_Q*(1+ceilLog2(B_G+1))+1, including exactly one trailing guard slot. -/
theorem generatedWitnessLength_eq {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) :
    generatedWitnessLength g code N =
      ((g.pinned code).compilerParameters N).coefficientCount *
        (1 + Nat.clog 2 (((g.pinned code).compilerParameters N).radius + 1)) + 1 :=
  witnessLength_eq _ _

/-- Generated check uses every entry of actual scalar G and t from the raw tape. -/
noncomputable def generatedR_KE {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (ω : GeneratedWitness g code N) : Bool :=
  R_KE (generatedStatement g code N bits) ω

noncomputable def generatedDecode {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (ω : GeneratedWitness g code N) :
    (g.pinned code).ScalarAnswer N :=
  unflattenAnswer (g.pinned code) N
    (decode ((g.pinned code).compilerParameters N).radius ω)

/-- Low-level magnitude arithmetic equals the norm of every compiler coefficient. -/
theorem generatedDecode_normSq {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (ω : GeneratedWitness g code N) :
    (∑ i, generatedDecode g code N ω i ^ 2) = magnitudeNormSq ω := by
  unfold generatedDecode
  rw [unflattenAnswer_normSq, decoded_norm]

/-- Canonical guard-valid encodings are checked against the actual compiler relation. -/
theorem generatedR_KE_iff {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (ω : GeneratedWitness g code N) :
    generatedR_KE g code N bits ω = true ↔
      guard ω = true ∧ Canonical ω ∧
        (g.pinned code).RawScalarComp N bits (generatedDecode g code N ω) := by
  unfold generatedR_KE generatedStatement
  rw [R_KE_iff, compilerStatement_relation_iff]
  rfl

/-- Encoding is defined for any integer scalar answer, not only Fwd's outputs. -/
noncomputable def encodeScalarAnswer {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (z : (g.pinned code).ScalarAnswer N) :
    GeneratedWitness g code N :=
  encode ((g.pinned code).compilerParameters N).radius (flattenAnswer (g.pinned code) N z)

/-- Every valid compiler answer yields a valid KE witness. -/
theorem generatedR_KE_complete {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (z : (g.pinned code).ScalarAnswer N) (hz : (g.pinned code).RawScalarComp N bits z) :
    generatedR_KE g code N bits (encodeScalarAnswer g code N z) = true := by
  apply R_KE_complete
  exact (compilerStatement_flatten_relation_iff (g.pinned code) N bits z).mpr hz

/-- Arbitrary accepted Boolean strings decode to actual scalar compiler answers. -/
theorem generatedR_KE_sound {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (ω : GeneratedWitness g code N) (hω : generatedR_KE g code N bits ω = true) :
    (g.pinned code).RawScalarComp N bits (generatedDecode g code N ω) :=
  (compilerStatement_relation_iff (g.pinned code) N bits _).mp
    (R_KE_sound (generatedStatement g code N bits) ω hω)

/-- The all-answer extraction endpoint: no honest-encoding premise is present. -/
theorem generatedR_KE_every_answer_Ext {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (ω : GeneratedWitness g code N) (hω : generatedR_KE g code N bits ω = true) :
    g.eval code (g.ScalarExt code N bits (generatedDecode g code N ω)) = true :=
  g.scalar_every_answer_Ext code N bits _ (generatedR_KE_sound g code N bits ω hω)

/-- An accepted string is exactly the encoding of the compiler answer it decodes. -/
theorem generated_accepted_reencode {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (ω : GeneratedWitness g code N) (hω : generatedR_KE g code N bits ω = true) :
    encodeScalarAnswer g code N (generatedDecode g code N ω) = ω := by
  unfold encodeScalarAnswer generatedDecode
  rw [flatten_unflatten]
  exact accepted_reencode (generatedStatement g code N bits) ω hω

/-- §6.2's honest ω is the actual scalar Fwd answer, canonically encoded. -/
noncomputable def encodedScalarFwd {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) (x : Fin a → Bool) :
    GeneratedWitness g code N :=
  encodeScalarAnswer g code N (g.ScalarFwd code N bits x)

@[simp] theorem encodedScalarFwd_guard {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) (x : Fin a → Bool) :
    guard (encodedScalarFwd g code N bits x) = true :=
  guard_encode _ _

/-- No tape-goodness, distinct-tag, or probabilistic exception is needed. -/
theorem encodedScalarFwd_valid {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) (x : Fin a → Bool)
    (hx : g.eval code x = true) :
    generatedR_KE g code N bits (encodedScalarFwd g code N bits x) = true :=
  generatedR_KE_complete g code N bits _ (g.ScalarFwd_complete code N bits x hx)

theorem generatedDecode_encodeScalarAnswer {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (z : (g.pinned code).ScalarAnswer N) (hz : (g.pinned code).RawScalarComp N bits z) :
    generatedDecode g code N (encodeScalarAnswer g code N z) = z := by
  have hr := (compilerStatement_flatten_relation_iff (g.pinned code) N bits z).mpr hz
  have hb := scalar_coordinate_bound _ _ hr
  dsimp only [compilerStatement] at hb
  unfold generatedDecode encodeScalarAnswer
  rw [decode_encode _ _ hb, unflatten_flatten]

/-- Encoding and decoding retain the exact Fwd integers before Ext runs. -/
theorem encodedScalarFwd_Ext {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) (x : Fin a → Bool)
    (hx : g.eval code x = true) :
    g.ScalarExt code N bits (generatedDecode g code N (encodedScalarFwd g code N bits x)) = x := by
  rw [encodedScalarFwd, generatedDecode_encodeScalarAnswer g code N bits _
    (g.ScalarFwd_complete code N bits x hx), g.ScalarExt_ScalarFwd]

/-- Guard-zero rejection holds for the entire generated domain, not just 0^L. -/
theorem generatedR_KE_reject_guard_zero {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (ω : GeneratedWitness g code N) (hg : guard ω = false) :
    generatedR_KE g code N bits ω = false :=
  R_KE_reject_guard_zero (generatedStatement g code N bits) ω hg

/-- KE witness existence and the public-descriptor evaluator's acceptance coincide. -/
theorem generatedR_KE_exists_iff_accepts {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) :
    (∃ ω : GeneratedWitness g code N, generatedR_KE g code N bits ω = true) ↔
      ∃ x : Fin a → Bool, g.eval code x = true := by
  constructor
  · rintro ⟨ω, hω⟩
    exact ⟨g.ScalarExt code N bits (generatedDecode g code N ω),
      generatedR_KE_every_answer_Ext g code N bits ω hω⟩
  · rintro ⟨x, hx⟩
    exact ⟨encodedScalarFwd g code N bits x, encodedScalarFwd_valid g code N bits x hx⟩

end NuSeal.KEWitnessEncoding
