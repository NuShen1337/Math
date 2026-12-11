import Theoretical.Hierarchy.H2.H2PanelAssignment

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel.Trainer

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound slots width adviceTapeCount

noncomputable section

variable {A : PolynomialSATBatchDecision} {n b : Nat}

open Family BinaryResidue.Uniform

def move (r : Scalar n) (u : Sample A n) : Sample A n :=
  (fun i => add (u.1 i) r, u.2)

private theorem id_mul {w : Nat} (hw : 0 < w) (p r : Coefficients w)
    [Fact (Irreducible (monicCandidate w p))] :
    multiply p r (subtract (encodedBit _ true) (encodedBit _ false)) = r := by
  obtain ⟨e, _, he, _⟩ := quotient_coordinates_exist p
  apply e.injective
  have mul (s t : Coefficients w) : quotientValue p (multiply p s t) =
      quotientValue p s * quotientValue p t := quotient_multiply hw p s t
  simp only [he, mul, quotient_subtract, encodedBit, ite_true, Bool.false_eq_true, ite_false,
    quotient_one hw, quotient_zero, sub_zero, mul_one]

theorem move_eq (r : Scalar n) (u : Sample A n) :
    move r u = translate (fun _ => true) (fun _ => false) r u := by
  obtain ⟨p, eq, irr, _, _⟩ := selected_parity_field n
  have same := Option.some.inj (eq.symm.trans (UniformLine.found n))
  subst p
  let : Fact (Irreducible (monicCandidate _ (UniformLine.modulus n))) := ⟨irr⟩
  have hw : 0 < arity n := width_pos _ _
  unfold move translate
  simp only [id_mul hw (UniformLine.modulus n) r]

variable {Z : Type} {s : Z → List Bool} {N : Z → Nat}

theorem move_timed (hn : Counts s N) (r : ∀ z, Scalar (N z))
    (hr : Writes s (fun z => BinaryResidue.Uniform.coeffs (r z))) (u : ∀ z, Sample A (N z))
    (hu : Writes s (fun z => Family.tape A (u z))) :
    Writes s (fun z => Family.tape A (move (r z) (u z))) := by
  obtain ⟨hh, _, coins, _, _⟩ := UniformLine.parameters hn
  let v := fun z => tableEquiv (N z) (arity (N z)) (fun i => vectorCode _ ((u z).1 i))
  have points : Writes s (fun z => List.ofFn (v z)) :=
    (hu.take coins).eq fun z => List.take_left' List.length_ofFn
  have rnd : Writes s (fun z => List.ofFn (tableEquiv _ _ (u z).2)) :=
    (hu.drop coins).eq fun z => List.drop_left' List.length_ofFn
  have read := Writes.subrow (hh.row N) (bits := fun z => v z.1) (points.row N)
    (fun z => z.2) (Counts.column s N)
  have point : Writes (rowInput s N) (fun z => BinaryResidue.Uniform.coeffs ((u z.1).1 z.2)) := by
    refine read.eq fun z => ?_
    rw [show v z.1 = tableEquiv _ _ (fun j => vectorCode _ ((u z.1).1 j)) from rfl,
      readTable_tableEquiv]
    rfl
  have displaced := add_writer (hh.row N) point (hr.row N)
  have flat := flat_timed hn hh (fun z i => vectorCode _ (add ((u z).1 i) (r z))) displaced
  exact flat.append rnd

variable (A) (P : Polynomial Nat) (M : Generator)

abbrev Params (n : Nat) := Transcript (P.eval n)

def train (a : Params P n) (v : Sample A n) : (offsets A).Key n :=
  let out := M.generate (frame (List.replicate n true)
    (frame (List.ofFn a) (Family.tape A v)))
  fun j => out[j.val]?.getD false

theorem train_timed (hn : Counts s N)
    (a : ∀ z, Params P (N z)) (ha : Writes s (fun z => List.ofFn (a z)))
    (v : ∀ z, Sample A (N z)) (hv : Writes s (fun z => Family.tape A (v z))) :
    Writes s (fun z => List.ofFn (train A P M (a z) (v z))) := by
  have len : Writes s (fun z => List.replicate (N z) true) := hn
  have out := (len.pair (ha.pair hv)).map (show Computes M.generate from ⟨M, rfl⟩)
  let m := fun z => (offsets A).bits (N z)
  apply Writes.digits ((offsets A).length hn)
  exact (out.row m).bit (Counts.column s m)

abbrev Key (n : Nat) := Transcript (P.eval n + arity n)

def split (a : Key P n) : Params P n × Scalar n :=
  let p := readPair (m := P.eval n) (n := arity n) a
  (p.1, (vectorCode _).symm p.2)

/-- The trainer sees no slot or query and generates one table per
displaced sample. The last step reads the required offset and uses
the query and the actual affine view to recover the assignment. -/
def program : Family A where
  bits n := P.eval n + arity n
  length hn := (hn.eval P).add (UniformLine.parameters hn).1
  generate _ a k q v :=
    let data := split P a
    let t := move data.2 (restore A k v)
    (offsets A).generate _ (train A P M data.1 t) k q v
  timed := by
    intro X s N hn x hx r hr i hi k hk a ha
    obtain ⟨head, rest⟩ := Writes.blocks (n := fun z => arity (N z)) (hn.eval P) ha
    have shiftBits : Writes s (fun z => BinaryResidue.Uniform.coeffs (split P (a z)).2) := by
      refine rest.eq fun z => ?_
      unfold split BinaryResidue.Uniform.coeffs
      simp only [Equiv.apply_symm_apply]
    have raw := restore_writer A hn k hk _ (Family.tape_writer A hn x hx r hr i hi k hk)
    have shifted := move_timed hn (fun z => (split P (a z)).2) shiftBits _ raw
    have table := train_timed A P M hn (fun z => (split P (a z)).1) head _ shifted
    exact (offsets A).timed hn x hx r hr i hi k hk _ table

theorem program_covers (a : Key P n) (z : Index A n) :
    (program A P M).covers a z ↔
      (offsets A).covers (train A P M (split P a).1 (move (split P a).2 z.1)) z := by
  simp only [covers, propose, program, restore_reference]

theorem choose_shift (a : Params P n) (r : Scalar n) :
    ∃ key : Key P n, split P key = (a, r) := by
  obtain ⟨key, h⟩ := H2Lowness.pair_onto_bits (P.eval n) (arity n) (a, vectorCode _ r)
  refine ⟨key, ?_⟩
  simp only [split, h, Equiv.symm_apply_apply]

def anchor (k : Fin (positions A n)) : Scalar n := shift (A := A) k 0

theorem alignment (z : Index A n) :
    view A (fun _ => true) z.1 z.2 =
      view A (fun _ => false) (move (anchor (A := A) z.2) z.1) z.2 := by
  have eq := aligned_view (fun _ => true) (fun _ => false) z.1 0 z.2
  rw [translate_zero] at eq
  rw [move_eq]
  exact eq

def lost (a : Params P n) (z : Index A n) :=
  let x := fun _ : Fin n => false
  possible x z.1 z.2 ∧ ¬ accepts x z.1 z.2 (train A P M a z.1)

theorem loss_eq (a : Params P n) (z : Index A n) :
    lost A P M a (move (anchor (A := A) z.2) z.1, z.2) ↔
      (∃ w, valid A z w) ∧
      ¬ (offsets A).covers (train A P M a (move (anchor (A := A) z.2) z.1)) z := by
  have e := alignment A z
  have query := Family.same_query _ _ _ _ _ e
  simp only [lost, possible, accepts, covers, valid, propose, query, e]

theorem loss_total (a : Params P n) :
    eventCount (Index A n)
      (fun z => lost A P M a (move (anchor (A := A) z.2) z.1, z.2)) =
      eventCount _ (lost A P M a) := by
  rw [← eventCount_equiv (Equiv.prodComm _ _) (lost A P M a)]
  conv_lhs => rw [← eventCount_equiv (Equiv.prodComm _ _)]
  rw [eventCount_pair, eventCount_pair]
  refine Finset.sum_congr rfl fun k _ => ?_
  change eventCount _ (fun u => lost A P M a (move (anchor (A := A) k) u, k)) =
    eventCount _ (fun u => lost A P M a (u, k))
  simp only [move_eq]
  exact uniform _ _ _ (fun u => lost A P M a (u, k))

private theorem count_splits {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (R E : I → Prop) (hit : J → I → Prop) (h : ∀ z, R z → ¬ E z → ∃ j, hit j z) :
    ∃ j, eventCount _ R ≤ eventCount _ E +
      Fintype.card J * eventCount _ (fun z => R z ∧ hit j z) := by
  classical
  let p := Fintype.equivFin J
  let S (i : Fin (Fintype.card J)) (z : I) := R z ∧ hit (p.symm i) z
  let total (i) := eventCount _ (S i)
  obtain ⟨i, _, best⟩ := Finset.exists_max_image Finset.univ total Finset.univ_nonempty
  have bound := (eventCount_union_fin S).trans (Finset.sum_le_sum fun a ha => best a ha)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bound
  refine ⟨p.symm i, le_trans ?_ (Nat.add_le_add_left bound _)⟩
  simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : R z
  · by_cases he : E z
    · simp [hz, he]
    obtain ⟨j, hj⟩ := h z hz he
    have hs : ∃ i, S i z := ⟨p j, hz, by simpa using hj⟩
    simp [hz, he, hs]
  · simp [hz]

/-- The training errors are charged once, even when the residual
depends on a whole bank of previous guesses. The displacement and
machine parameter are fixed across all test samples. -/
theorem transfer (a : Params P n) (R : Index A n → Prop) (sat : ∀ z, R z → ∃ w, valid A z w) :
    ∃ key : Key P n, eventCount _ R ≤ eventCount _ (lost A P M a) +
      Fintype.card (Scalar n) * eventCount _ (fun z => R z ∧ (program A P M).covers key z) := by
  let E (z : Index A n) := lost A P M a (move (anchor (A := A) z.2) z.1, z.2)
  let H (r : Scalar n) (z : Index A n) :=
    (offsets A).covers (train A P M a (move r z.1)) z
  have supply (z : Index A n) (hz : R z) (ok : ¬ E z) : ∃ r, H r z := by
    refine ⟨anchor (A := A) z.2, ?_⟩
    by_contra bad
    exact ok ((loss_eq A P M a z).mpr ⟨sat z hz, bad⟩)
  obtain ⟨r, hr⟩ := count_splits R E H supply
  obtain ⟨key, hkey⟩ := choose_shift P a r
  refine ⟨key, ?_⟩
  simp only [program_covers, hkey]
  rw [← loss_total A P M a]
  exact hr

theorem rate (a : Params P n)
    (small : 2 * scale A n * eventCount _ (lost A P M a) ≤ Fintype.card (Sample A n))
    {p : Nat} (enough : 2 * Fintype.card (Scalar n) ≤ p) :
    (program A P M).rate n p := by
  intro k _ bank large
  obtain ⟨key, bound⟩ := transfer A P M a ((program A P M).leftOver bank) fun z hz => hz.1
  have less := small.trans_lt large
  rw [mul_comm 2, mul_assoc] at less
  have lt := Nat.lt_of_mul_lt_mul_left less
  refine ⟨key, le_trans ?_ (Nat.mul_le_mul_right _ enough)⟩
  rw [mul_assoc]
  omega

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel.Trainer
