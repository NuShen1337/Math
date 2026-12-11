import Theoretical.Hierarchy.H2.H2AffinePanel

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound slots width adviceTapeCount

noncomputable section

variable {A : PolynomialSATBatchDecision} {n b : Nat}

open H2Closure.FirstAssignment

/-- One offset per slot. Even for a fixed key, the generated assignment
depends on the SAT word and on the affine point and simulator coins. -/
def offsets (A : PolynomialSATBatchDecision) : Family A where
  bits n := positions A n * width A (limit n)
  length hn := (positions_writer A hn).mul (width_writer A (limit_writer hn))
  generate _ a k q u := offset (readTable a k) (Family.preference A k q u)
  timed hn x hx r hr i hi k hk a ha := by
    have w := width_writer A (limit_writer hn)
    have key := Writes.subrow w (bits := a) ha k hk
    have word := occurrence_writer A hn x hx r hr i hi k hk
    have tape := Family.tape_writer A hn x hx r hr i hi k hk
    exact offset_timed w _ _ key (Family.preference_writer A hn k hk _ word _ tape)

def accepts (x : Transcript n) (u : Sample A n) (k : Fin (positions A n))
    (a : (offsets A).Key n) :=
  (paddedCircuit (width A (limit n)) (occurrence A n x u k)).eval
    ((offsets A).propose x u k a) = true

def possible (x : Transcript n) (u : Sample A n) (k : Fin (positions A n)) :=
  ∃ a : Assignment A n, (paddedCircuit (width A (limit n)) (occurrence A n x u k)).eval a = true

/-- Encode a labelled training tape. All later evaluations of the
resulting key use only the program inputs and the stored offsets. -/
def learn (y : Transcript n) (u : Sample A n)
    (labels : Fin (positions A n) → Assignment A n) : (offsets A).Key n :=
  tableEquiv _ _ fun k => offset (labels k)
    (Family.preference A k (occurrence A n y u k) (view A y u k))

private theorem unmask {q w : Nat} (labels pref : Fin q → Transcript w) (k : Fin q) :
    offset (readTable (tableEquiv q w fun i => offset (labels i) (pref i)) k) (pref k) = labels k := by
  rw [readTable_tableEquiv]
  funext j
  simp [offset]

theorem recover (y : Transcript n) (u : Sample A n)
    (labels : Fin (positions A n) → Assignment A n) (k : Fin (positions A n)) :
    (offsets A).propose y u k (learn y u labels) = labels k := by
  exact unmask labels (fun i => Family.preference A i (occurrence A n y u i) (view A y u i)) k

/-- The same offsets decode on a different input and sample at a matched slot. -/
theorem reuse (x y : Transcript n) (u : Sample A n) (r : Scalar n)
    (k : Fin (positions A n)) (labels : Fin (positions A n) → Assignment A n) :
    (offsets A).propose x (translate x y r u) k
      (learn y (translate x y (shift (A := A) k r) u) labels) = labels k := by
  rw [← recover y (translate x y (shift (A := A) k r) u) labels k]
  unfold Family.propose
  rw [aligned_query x y u r k, aligned_view x y u r k]

/-- The existence statement supplies labels for each *training* tape.
It makes no computational assumption about finding these labels. -/
theorem trained (y : Transcript n) :
    ∃ keys : Sample A n → (offsets A).Key n, ∀ (x : Transcript n) (u : Sample A n)
      (r : Scalar n) (k : Fin (positions A n)), possible x (translate x y r u) k →
        accepts x (translate x y r u) k (keys (translate x y (shift (A := A) k r) u)) := by
  classical
  have supply (v : Sample A n) (k : Fin (positions A n)) : ∃ a : Assignment A n,
      possible y v k → (paddedCircuit (width A (limit n)) (occurrence A n y v k)).eval a = true := by
    by_cases h : possible y v k
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun _ => hw⟩
    exact ⟨fun _ => false, fun h' => (h h').elim⟩
  choose labels good using supply
  refine ⟨fun v => learn y v (labels v), fun x u r k sat => ?_⟩
  unfold accepts
  rw [reuse, aligned_query x y u r k]
  apply good
  unfold possible at *
  rwa [aligned_query x y u r k] at sat

private theorem cover_bound {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (R : I → Prop) (P : J → I → Prop) (h : ∀ z, R z → ∃ j, P j z) :
    ∃ j, eventCount _ R ≤ Fintype.card J * eventCount _ (fun z => R z ∧ P j z) := by
  classical
  have pos (T : J → Prop) (i : J) (ok : T i) : 1 ≤ eventCount _ T :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok⟩⟩
  let E (z : I × J) := R z.1 ∧ P z.2 z.1
  let hits (j : J) := eventCount _ (fun z => E (z, j))
  obtain ⟨j, _, best⟩ := Finset.exists_max_image Finset.univ hits Finset.univ_nonempty
  refine ⟨j, le_trans (b := eventCount _ E) ?_ ?_⟩
  · rw [eventCount_pair, eventCount, Finset.card_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : R i
    · simp only [hi, ite_true]
      obtain ⟨k, hk⟩ := h i hi
      exact pos _ k ⟨hi, hk⟩
    · simp [hi]
  · rw [← eventCount_equiv (Equiv.prodComm J I) E, eventCount_pair]
    exact (Finset.sum_le_sum fun i h' => best i h').trans_eq (by simp [hits, E])

abbrev Site (A : PolynomialSATBatchDecision) (n : Nat) := Scalar n × Fin (positions A n)

def onPanel (x y : Transcript n) (u : Sample A n) (R : Site A n → Prop) :=
  ∀ z, R z → possible x (translate x y z.1 u) z.2

def otherHits (x y : Transcript n) (u : Sample A n) (R : Site A n → Prop)
    (a : (offsets A).Key n) (s : Scalar n) (z : Site A n) :=
  R z ∧ translate x y z.1 u ≠ translate x y s u ∧
    accepts x (translate x y z.1 u) z.2 a

/-- For every residual set of satisfiable occurrences in one panel, a
single key from that panel succeeds on at least 1 / |F| of the set.
We discard every hit on the very tape used to construct that key. -/
theorem within_panel (y : Transcript n) :
    ∃ keys : Sample A n → (offsets A).Key n, ∀ (x : Transcript n), x ≠ y →
      ∀ (u : Sample A n) (R : Site A n → Prop), onPanel x y u R →
        ∃ s, eventCount _ R ≤ Fintype.card (Scalar n) *
          eventCount _ (otherHits x y u R (keys (translate x y s u)) s) := by
  obtain ⟨keys, good⟩ := trained (A := A) y
  refine ⟨keys, fun x xy u R sat => ?_⟩
  exact cover_bound R (fun s z =>
    translate x y z.1 u ≠ translate x y s u ∧
    accepts x (translate x y z.1 u) z.2 (keys (translate x y s u))) fun z hz =>
      ⟨shift (A := A) z.2 z.1, Ne.symm (off_diagonal x y u xy z.1 z.2), good x u _ _ (sat z hz)⟩

theorem parity_panel_coverage (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ (A : PolynomialSATBatchDecision) (P : Polynomial Nat), Accurate A ∧
      ∀ (n : Nat) (y : Transcript n), ∃ keys : Sample A n → (offsets A).Key n,
        ∀ (x : Transcript n), x ≠ y → ∀ (u : Sample A n) (R : Site A n → Prop),
          onPanel x y u R → ∃ s, eventCount _ R ≤ P.eval n *
            eventCount _ (otherHits x y u R (keys (translate x y s u)) s) := by
  obtain ⟨A, acc, _⟩ := parity_advice h
  obtain ⟨P, hp⟩ := scalar_bound
  refine ⟨A, P, acc, fun n y => ?_⟩
  obtain ⟨keys, train⟩ := within_panel (A := A) y
  refine ⟨keys, fun x xy u R sat => ?_⟩
  obtain ⟨s, bound⟩ := train x xy u R sat
  exact ⟨s, bound.trans (Nat.mul_le_mul_right _ (hp n))⟩

private theorem add_zero_mul {w : Nat} (hw : 0 < w) (p a d : Coefficients w)
    [Fact (Irreducible (monicCandidate w p))] :
    add d (multiply p 0 a) = d := by
  change add d (multiply p (fun _ => 0) a) = d
  obtain ⟨e, _, he, _⟩ := quotient_coordinates_exist p
  apply e.injective
  have mul (s t : Coefficients w) : quotientValue p (multiply p s t) =
      quotientValue p s * quotientValue p t := quotient_multiply hw p s t
  rw [he, he, quotient_add, mul, quotient_zero, zero_mul, add_zero]

theorem translate_zero (x y : Transcript n) (u : Sample A n) :
    translate x y 0 u = u := by
  obtain ⟨p, eq, irr, _, _⟩ := selected_parity_field n
  have same := Option.some.inj (eq.symm.trans (UniformLine.found n))
  subst p
  let : Fact (Irreducible (monicCandidate _ (UniformLine.modulus n))) := ⟨irr⟩
  have hw : 0 < arity n := width_pos _ _
  unfold translate
  exact Prod.ext (funext fun i => add_zero_mul hw (UniformLine.modulus n)
    (subtract (encodedBit _ (x i)) (encodedBit _ (y i))) (u.1 i)) rfl

def pairedHits (y : Transcript n) (R : Index A n → Prop)
    (keys : Sample A n → (offsets A).Key n) (s : Scalar n) (z : Index A n) :=
  let v := translate (fun _ => true) y s z.1
  R z ∧ z.1 ≠ v ∧ (offsets A).covers (keys v) z

/-- One scalar is fixed before drawing a test tape. The training tape
is also uniform by `uniform`, but the two tapes are dependent. -/
theorem paired_coverage (y : Transcript n) (xy : (fun _ => true) ≠ y) :
    ∃ keys : Sample A n → (offsets A).Key n,
      ∀ R : Index A n → Prop, (∀ z, R z → ∃ a, valid A z a) →
        ∃ s, eventCount _ R ≤ Fintype.card (Scalar n) * eventCount _ (pairedHits y R keys s) := by
  let x : Transcript n := fun _ => true
  obtain ⟨keys, good⟩ := trained (A := A) y
  refine ⟨keys, fun R sat => ?_⟩
  apply cover_bound R (fun s z => z.1 ≠ translate x y s z.1 ∧
    (offsets A).covers (keys (translate x y s z.1)) z)
  intro z hz
  have diag := off_diagonal x y z.1 xy 0 z.2
  have hit := good x z.1 0 z.2
  rw [translate_zero] at diag hit
  exact ⟨_, diag.symm, hit (sat z hz)⟩

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel
