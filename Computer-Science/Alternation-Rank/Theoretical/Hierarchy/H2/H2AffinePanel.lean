import Theoretical.Hierarchy.H2.H2RawGenerator

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound slots width adviceTapeCount

noncomputable section

variable {A : PolynomialSATBatchDecision} {n b : Nat}

abbrev Scalar (n : Nat) := Coefficients (arity n)

theorem scalar_card (n : Nat) : Fintype.card (Scalar n) = 2 ^ arity n := by
  simp [Scalar, Coefficients, ZMod.card]

theorem scalar_bound : ∃ P : Polynomial Nat, ∀ n, Fintype.card (Scalar n) ≤ P.eval n := by
  obtain ⟨P, hp⟩ := unary_bound (f := fun n => 2 ^ arity n)
    (UniformLine.parameters (Writes.input (id : List Bool → List Bool)).length).2.1
  exact ⟨P, fun n => (scalar_card n).trans_le (hp n)⟩

/-- Move along one field line in direction space, keeping all simulator coins. -/
def translate (x y : Transcript n) (r : Scalar n) (u : Sample A n) : Sample A n :=
  (fun i => add (u.1 i) (multiply (UniformLine.modulus n) r
    (subtract (encodedBit _ (x i)) (encodedBit _ (y i)))), u.2)

def shift (k : Fin (positions A n)) : Scalar n ≃ Scalar n :=
  Equiv.addRight (inverse (UniformLine.modulus n) (Family.node A k))

private theorem align {w : Nat} (hw : 0 < w) (p a d r X Y : Coefficients w)
    [Fact (Irreducible (monicCandidate w p))] (nz : quotientValue p a ≠ 0) :
    add X (multiply p a (add d (multiply p r (subtract X Y)))) =
      add Y (multiply p a (add d (multiply p (add r (inverse p a)) (subtract X Y)))) := by
  obtain ⟨e, _, he, _⟩ := quotient_coordinates_exist p
  apply e.injective
  have mul (s t : Coefficients w) : quotientValue p (multiply p s t) =
      quotientValue p s * quotientValue p t := quotient_multiply hw p s t
  simp only [he, mul, quotient_inverse hw, quotient_subtract, quotient_add]
  generalize quotientValue p X = x, quotientValue p Y = y, quotientValue p d = v,
    quotientValue p r = s, quotientValue p a = t at *
  rw [add_mul s, ← add_assoc v, mul_add t _ (t⁻¹ * _), mul_inv_cancel_left₀ nz]
  abel

private theorem right_add {h : Nat} (r t : Coefficients h) : Equiv.addRight t r = add r t := rfl

theorem shift_eq (k : Fin (positions A n)) (r : Scalar n) :
    shift (A := A) k r = add r (inverse (UniformLine.modulus n) (Family.node A k)) :=
  right_add _ _

private theorem align_all {w : Nat} {R : Type} (hw : 0 < w) (p a r : Coefficients w)
    [Fact (Irreducible (monicCandidate w p))] (nz : quotientValue p a ≠ 0)
    (x y : Transcript n) (u : (Fin n → Coefficients w) × R) :
    let tr (s : Coefficients w) := (fun i => add (u.1 i) (multiply p s
      (subtract (encodedBit _ (x i)) (encodedBit _ (y i)))), u.2)
    (affinePointCode p x a (tr r).1, (tr r).2) =
      (affinePointCode p y a (tr (add r (inverse p a))).1, (tr (add r (inverse p a))).2) := by
  intro tr
  exact Prod.ext (funext fun i => align hw _ _ (u.1 i) r (encodedBit _ (x i))
    (encodedBit _ (y i)) nz) rfl

private theorem form (z : Transcript n) (u : Sample A n) (k : Fin (positions A n)) :
    view A z u k = (affinePointCode (UniformLine.modulus n) z (Family.node A k) u.1, u.2) := by
  unfold view Family.node
  rfl

theorem aligned_view (x y : Transcript n) (u : Sample A n)
    (r : Scalar n) (k : Fin (positions A n)) :
    view A x (translate x y r u) k = view A y (translate x y (shift (A := A) k r) u) k := by
  obtain ⟨p, eq, irr, _, nz⟩ := selected_parity_field n
  have same := Option.some.inj (eq.symm.trans (UniformLine.found n))
  subst p
  let : Fact (Irreducible (monicCandidate _ (UniformLine.modulus n))) := ⟨irr⟩
  let ji := (finProdFinEquiv.symm k : Fin (degree n + 1) × Fin (arity n * block A n))
  have hw : 0 < arity n := width_pos _ _
  have hnode : quotientValue (UniformLine.modulus n) (Family.node A k) ≠ 0 := nz ji.1
  rw [form, form, shift_eq]
  unfold translate
  exact align_all hw _ _ r hnode x y u

theorem aligned_query (x y : Transcript n) (u : Sample A n)
    (r : Scalar n) (k : Fin (positions A n)) :
    occurrence A n x (translate x y r u) k =
      occurrence A n y (translate x y (shift (A := A) k r) u) k :=
  Family.same_query _ _ _ _ _ (aligned_view x y u r k)

theorem panel_law (x y : Transcript n) (u : Sample A n)
    (k : Fin (positions A n)) (P : List Bool → Sample A n → Prop) :
    eventCount _ (fun r => P (occurrence A n x (translate x y r u) k)
      (view A x (translate x y r u) k)) =
    eventCount _ (fun r => P (occurrence A n y (translate x y r u) k)
      (view A y (translate x y r u) k)) := by
  conv_rhs => rw [← eventCount_equiv (shift (A := A) k)]
  exact congrArg (eventCount _) (funext fun r =>
    congrArg₂ P (aligned_query x y u r k) (aligned_view x y u r k))

theorem errors (x y : Transcript n) (u : Sample A n)
    (G : Family A) (bank : G.Bank n b) :
    (∑ k, eventCount _ (fun r => G.wrong x bank k (translate x y r u))) =
      ∑ k, eventCount _ (fun r => G.wrong y bank k (translate x y r u)) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← eventCount_equiv (shift (A := A) k)]
  exact congrArg (eventCount _) (funext fun r =>
    propext (G.same_slot x y _ _ bank k (aligned_view x y u r k)))

private theorem scalar_inj {w : Nat} (hw : 0 < w) (p d r s : Coefficients w)
    [Fact (Irreducible (monicCandidate w p))] (x y : Bool) (xy : x ≠ y)
    (e : add d (multiply p r (subtract (encodedBit w x) (encodedBit w y))) =
      add d (multiply p s (subtract (encodedBit w x) (encodedBit w y)))) : r = s := by
  let z := subtract (encodedBit w x) (encodedBit w y)
  have nz : quotientValue p z ≠ 0 := by
    unfold z
    rw [quotient_subtract, sub_ne_zero]
    cases x <;> cases y <;> simp [encodedBit, quotient_zero, quotient_one hw] at xy ⊢
  have eq := congrArg (quotientValue p) e
  have mul (a b : Coefficients w) : quotientValue p (multiply p a b) =
      quotientValue p a * quotientValue p b := quotient_multiply hw p a b
  rw [quotient_add, quotient_add, add_right_inj, mul, mul] at eq
  obtain ⟨f, _, hf, _⟩ := quotient_coordinates_exist p
  apply f.injective
  rw [hf, hf]
  exact mul_right_cancel₀ nz eq

theorem distinct (x y : Transcript n) (u : Sample A n) (xy : x ≠ y) :
    Function.Injective (fun r => translate x y r u) := by
  obtain ⟨p, eq, irr, _, _⟩ := selected_parity_field n
  have same := Option.some.inj (eq.symm.trans (UniformLine.found n))
  subst p
  let : Fact (Irreducible (monicCandidate _ (UniformLine.modulus n))) := ⟨irr⟩
  have hw : 0 < arity n := width_pos _ _
  have has : ∃ i, x i ≠ y i := by
    by_contra! he
    exact xy (funext he)
  obtain ⟨i, hi⟩ := has
  intro r s e
  exact scalar_inj hw (UniformLine.modulus n) (u.1 i) r s (x i) (y i) hi
    (congrArg (fun v : Sample A n => v.1 i) e)

/-- A fixed displacement preserves the uniform law on the full sample. -/
theorem uniform (x y : Transcript n) (r : Scalar n) (P : Sample A n → Prop) :
    eventCount _ (fun u => P (translate x y r u)) = eventCount _ P := by
  let v : Dir n := fun i => multiply (UniformLine.modulus n) r
    (subtract (encodedBit _ (x i)) (encodedBit _ (y i)))
  let e := Equiv.prodCongr (Equiv.addRight v) (Equiv.refl (Random A n))
  have eq (u : Sample A n) : e u = translate x y r u := by
    apply Prod.ext _ rfl
    exact funext fun i => right_add (u.1 i) (v i)
  simpa only [eq] using eventCount_equiv e P

private theorem no_fixed {w : Nat} (hw : 0 < w) (p a r : Coefficients w)
    [Fact (Irreducible (monicCandidate w p))] (nz : quotientValue p a ≠ 0) :
    add r (inverse p a) ≠ r := by
  intro eq
  have h := congrArg (quotientValue p) eq
  rw [quotient_add, quotient_inverse hw, add_eq_left] at h
  exact inv_ne_zero nz h

/-- The matching sample really is different for different inputs. -/
theorem off_diagonal (x y : Transcript n) (u : Sample A n) (xy : x ≠ y)
    (r : Scalar n) (k : Fin (positions A n)) :
    translate x y (shift (A := A) k r) u ≠ translate x y r u := by
  obtain ⟨p, eq, irr, _, nz⟩ := selected_parity_field n
  have same := Option.some.inj (eq.symm.trans (UniformLine.found n))
  subst p
  let : Fact (Irreducible (monicCandidate _ (UniformLine.modulus n))) := ⟨irr⟩
  let ji := (finProdFinEquiv.symm k : Fin (degree n + 1) × Fin (arity n * block A n))
  have hw : 0 < arity n := width_pos _ _
  have hnode : quotientValue (UniformLine.modulus n) (Family.node A k) ≠ 0 := nz ji.1
  intro same
  have fix := distinct x y u xy same
  rw [shift_eq] at fix
  exact no_fixed hw _ _ r hnode fix

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel
