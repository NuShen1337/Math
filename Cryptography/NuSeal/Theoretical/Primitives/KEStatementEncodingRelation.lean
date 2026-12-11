import Theoretical.Primitives.KEStatementEncodingPadded

set_option backward.isDefEq.respectTransparency false

/-! # Exact typed and generated laws for canonical raw KE statements -/
namespace NuSeal.KEStatementEncoding
open KEWitnessEncoding Compiler
open scoped BigOperators

/-- Attach the expected public parameters to a supplied matrix and target. -/
def setPublic (p : Layout) (ξ : Statement p.rows p.coefficients) :
    Statement p.rows p.coefficients where
  q := p.q
  radius := p.radius
  matrix := ξ.matrix
  target := ξ.target

/-- Explicit canonical typed domain, with ordinary arithmetic bounds. -/
def StatementCanonical (p : Layout) (ξ : Statement p.rows p.coefficients) : Prop :=
  ξ.q = p.q ∧ ξ.radius = p.radius ∧
  (∀ i j, 0 ≤ ξ.matrix i j ∧ ξ.matrix i j < (p.q : Int)) ∧
  (∀ i, 0 ≤ ξ.target i ∧ ξ.target i < (p.q : Int))

theorem normalize_eq (p : Layout) (ξ : Statement p.rows p.coefficients)
    (hc : StatementCanonical p ξ) : normalize p ξ = ξ := by
  cases ξ with
  | mk q radius matrix target =>
    rcases hc with ⟨hq, hr, hG, ht⟩
    dsimp only at hq hr hG ht
    subst q
    subst radius
    unfold normalize
    congr 1
    · funext i j
      simp only [residue, Int.emod_eq_of_lt (hG i j).1 (hG i j).2,
        Int.toNat_of_nonneg (hG i j).1]
    · funext i
      simp only [residue, Int.emod_eq_of_lt (ht i).1 (ht i).2,
        Int.toNat_of_nonneg (ht i).1]

theorem rawCandidate_encodeRaw_canonical (p : Layout) (hq : 0 < p.q)
    (ξ : Statement p.rows p.coefficients) (hc : StatementCanonical p ξ) :
    rawCandidate p (encodeRaw p ξ) = ξ := by
  rw [rawCandidate_encodeRaw p hq, normalize_eq p ξ hc]

theorem candidate_encode_canonical (p : Layout) {kap : Nat} (hq : 0 < p.q)
    (hfit : rawLength p ≤ kap) (ξ : Statement p.rows p.coefficients)
    (hc : StatementCanonical p ξ) : candidate p (encode p kap ξ) = ξ := by
  rw [candidate_encode p hq hfit, normalize_eq p ξ hc]

theorem modEq_sum {α : Type*} (s : Finset α) (q : Int) (f g : α → Int)
    (h : ∀ i ∈ s, Int.ModEq q (f i) (g i)) :
    Int.ModEq q (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem normalize_mulVec_modEq (p : Layout) (hq : 0 < p.q)
    (ξ : Statement p.rows p.coefficients) (z : Fin p.coefficients → Int) (i : Fin p.rows) :
    Int.ModEq (p.q : Int) ((normalize p ξ).matrix.mulVec z i) (ξ.matrix.mulVec z i) := by
  unfold Matrix.mulVec dotProduct
  apply modEq_sum
  intro j _
  change Int.ModEq (p.q : Int) ((residue p.q (ξ.matrix i j) : Int) * z j) _
  rw [residue_cast hq]
  exact (Int.mod_modEq (ξ.matrix i j) p.q).mul_right (z j)

theorem normalize_relation_iff (p : Layout) (hq : 0 < p.q)
    (ξ : Statement p.rows p.coefficients) (z : Fin p.coefficients → Int) :
    ScalarRelation (normalize p ξ) z ↔ ScalarRelation (setPublic p ξ) z := by
  change ((∀ i, Int.ModEq (p.q : Int) ((normalize p ξ).matrix.mulVec z i)
    (residue p.q (ξ.target i))) ∧ normSq z ≤ (p.radius : Int)^2) ↔
      ((∀ i, Int.ModEq (p.q : Int) (ξ.matrix.mulVec z i) (ξ.target i)) ∧
        normSq z ≤ (p.radius : Int)^2)
  have hm := normalize_mulVec_modEq p hq ξ z
  have ht : ∀ i, Int.ModEq (p.q : Int) (residue p.q (ξ.target i)) (ξ.target i) := by
    intro i
    rw [residue_cast hq]
    exact Int.mod_modEq _ _
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨fun i => (hm i).symm.trans ((h i).trans (ht i)), hn⟩
  · rintro ⟨h, hn⟩
    exact ⟨fun i => (hm i).trans ((h i).trans (ht i).symm), hn⟩

theorem R_KE_normalize (p : Layout) (hq : 0 < p.q)
    (ξ : Statement p.rows p.coefficients) (ω : Witness p.coefficients p.radius) :
    R_KE (normalize p ξ) ω = R_KE (setPublic p ξ) ω := by
  apply Bool.eq_iff_iff.mpr
  rw [R_KE_iff, R_KE_iff, normalize_relation_iff p hq]
  rfl

/-- Exact encoded-statement verification, including arbitrary signed G and t.
Only their residues are serialized; the witness and its norm remain unchanged. -/
theorem rawR_KE_encode (p : Layout) {kap : Nat} (hq : 0 < p.q)
    (hfit : rawLength p ≤ kap) (ξ : Statement p.rows p.coefficients)
    (ω : Witness p.coefficients p.radius) :
    rawR_KE p (encode p kap ξ) ω = R_KE (setPublic p ξ) ω := by
  apply Bool.eq_iff_iff.mpr
  rw [rawR_KE_iff, R_KE_iff]
  have hv : Valid p (encode p kap ξ) := (valid_iff p _).mp (valid_encode p hq hfit ξ)
  simp only [hv, true_and]
  change (guard ω = true ∧ Canonical ω ∧ ScalarRelation (candidate p (encode p kap ξ))
    (KEWitnessEncoding.decode p.radius ω)) ↔
      (guard ω = true ∧ Canonical ω ∧ ScalarRelation (setPublic p ξ)
        (KEWitnessEncoding.decode p.radius ω))
  rw [candidate_encode p hq hfit, normalize_relation_iff p hq]

/-- Expected fields of the original generated compiler statement. -/
noncomputable def generatedLayout {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) : Layout where
  rows := ((g.pinned code).compilerParameters N).n
  coefficients := ((g.pinned code).compilerParameters N).coefficientCount
  q := ((g.pinned code).compilerParameters N).q
  radius := ((g.pinned code).compilerParameters N).radius

theorem generatedLayout_q_pos {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) : 0 < (generatedLayout g code N).q :=
  ((parameter_prime_minimum ((g.pinned code).compilerParameters N)).1).pos

noncomputable def generatedKappa {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N repeatedPayload : Nat) : Nat :=
  kappa (generatedLayout g code N) N repeatedPayload

noncomputable def encodedGeneratedStatement {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N repeatedPayload : Nat) (bits : List Bool) :
    StatementBits (generatedKappa g code N repeatedPayload) :=
  encode (generatedLayout g code N) (generatedKappa g code N repeatedPayload)
    (generatedStatement g code N bits)

@[simp] theorem encodedGeneratedStatement_valid {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N repeatedPayload : Nat) (bits : List Bool) :
    valid (generatedLayout g code N)
      (encodedGeneratedStatement g code N repeatedPayload bits) = true :=
  valid_encode _ (generatedLayout_q_pos g code N) (rawLength_le_kappa _ _ _) _

/-- Exact law on every generated tape and every Boolean witness, without an
honest-encoding or accepted-answer premise. -/
theorem encodedGeneratedStatement_R_KE {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N repeatedPayload : Nat) (bits : List Bool)
    (ω : GeneratedWitness g code N) :
    rawR_KE (generatedLayout g code N)
      (encodedGeneratedStatement g code N repeatedPayload bits) ω =
        generatedR_KE g code N bits ω := by
  exact rawR_KE_encode (generatedLayout g code N) (generatedLayout_q_pos g code N)
    (rawLength_le_kappa _ N repeatedPayload) (generatedStatement g code N bits) ω

/-- Every raw accepted Boolean answer yields Ext, including answers never
returned by the forward algorithm. -/
theorem raw_generated_every_answer_Ext {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N repeatedPayload : Nat) (bits : List Bool)
    (ω : GeneratedWitness g code N)
    (hω : rawR_KE (generatedLayout g code N)
      (encodedGeneratedStatement g code N repeatedPayload bits) ω = true) :
    g.eval code (g.ScalarExt code N bits (generatedDecode g code N ω)) = true := by
  rw [encodedGeneratedStatement_R_KE] at hω
  exact generatedR_KE_every_answer_Ext g code N bits ω hω

/-- The actual generated Fwd witness is accepted by the raw parser and relation. -/
theorem raw_encodedScalarFwd_valid {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N repeatedPayload : Nat) (bits : List Bool) (x : Fin a → Bool)
    (hx : g.eval code x = true) :
    rawR_KE (generatedLayout g code N)
      (encodedGeneratedStatement g code N repeatedPayload bits)
      (encodedScalarFwd g code N bits x) = true := by
  rw [encodedGeneratedStatement_R_KE]
  exact encodedScalarFwd_valid g code N bits x hx

end NuSeal.KEStatementEncoding
