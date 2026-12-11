import Theoretical.Hierarchy.H2.H2WireCoverage
import Theoretical.Semantic.SemanticGraphE7

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Polarity

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert SemanticGraph ActualRankEncoding ThresholdEncoding

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {w n : Nat}

/-- Place the formula in the last row of a system whose earlier
rows are constants. The last row sees each formula variable as a
distinct predecessor, so the existing graph algorithm reads both signs. -/
private def system (p : UnboundedFormula (Fin w)) : RawSystem where
  q := w + 1
  witnessBits := 0
  verify i := if h : i.val = w then
    BooleanCircuit.ofFormula (h.symm ▸ p) else BooleanCircuit.constant _ false

private theorem final_row (p : UnboundedFormula (Fin w)) :
    (system p).verify (Fin.last w) = BooleanCircuit.ofFormula p :=
  dite_eq_left (show (Fin.last w).val = w from rfl)

private def pack (q : List Bool) : List Bool :=
  let m := (indexOnes.apply false q).length
  unary (m+1) ++ unary 0 ++ frameWords (List.ofFn fun i : Fin (m+1) =>
    unary 1 ++ (if i.val = m then q else unary i.val ++ [false,false,false]))

private theorem pack_eq (p : UnboundedFormula (Fin w)) :
    pack (SATQueryCertificate.encode ⟨w,p⟩) = (system p).encode := by
  have hw : (indexOnes.apply false (SATQueryCertificate.encode ⟨w,p⟩)).length = w :=
    (readUnary_some_vals (readUnary_encode w (encodeFormula p))).1
  unfold pack
  rw [hw, RawSystem.encode]
  dsimp only
  apply congrArg (fun xs => unary (w + 1) ++ unary 0 ++ frameWords (List.ofFn (n := w+1) xs))
  funext i
  by_cases hi : i.val = w
  · obtain rfl : i = Fin.last w := Fin.ext hi
    rw [ite_eq_left hi]
    rw [final_row]
    simp [SATQueryCertificate.encode, encodeCircuit, encodeFields,
      BooleanCircuit.ofFormula, List.finRange_succ]
    rfl
  have hv : (system p).verify i = BooleanCircuit.constant _ false := dite_eq_right hi
  rw [ite_eq_right hi, hv]
  simp [encodeCircuit, encodeFields, BooleanCircuit.constant, BooleanCircuit.ofFormula,
    List.finRange_succ, encodeFormula, system]

private theorem circuit_eq (p : UnboundedFormula (Fin w)) (j : Fin w) :
    circuitPolarity (BooleanCircuit.ofFormula p) j = formulaPolarity false p j := by
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
    simp [circuitPolarity, BooleanCircuit.ofFormula, circuitPrefixPolarity, apply_ite Prod.fst, apply_ite Prod.snd]

private def raw (q : List Bool) := syntacticGraphBits (pack q)

def signs (q : List Bool) (j : Nat) : Bool × Bool :=
  let m := (indexOnes.apply false q).length
  let pos := j + (m+1)*m
  ((raw q)[pos]?.getD false, ((raw q).drop ((m+1)*(m+1)))[pos]?.getD false)

private theorem raw_eq (p : UnboundedFormula (Fin w)) :
    raw (SATQueryCertificate.encode ⟨w,p⟩) = encodeSigns (syntacticSigns (system p)) := by
  simp [raw, pack_eq, syntacticGraphBits, rawSystem_decode_encode]

theorem signs_eq (p : UnboundedFormula (Fin w)) (j : Fin w) :
    signs (SATQueryCertificate.encode ⟨w,p⟩) j.val = formulaPolarity false p j := by
  have hw : (indexOnes.apply false (SATQueryCertificate.encode ⟨w,p⟩)).length = w :=
    (readUnary_some_vals (readUnary_encode w (encodeFormula p))).1
  have he := readSigns_encode (syntacticSigns (system p)) []
  rw [List.append_nil] at he
  unfold signs
  rw [hw, raw_eq]
  dsimp only
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
  let r := readSigns (w + 1) (encodeSigns (syntacticSigns (system p)))
  change (r.positive (Fin.last w) j, r.negative (Fin.last w) j) = _
  have er : r = syntacticSigns (system p) := he
  rw [er]
  unfold syntacticSigns
  dsimp only
  rw [final_row]
  exact circuit_eq p j

variable {Z : Type} {s : Z → List Bool} {q : Z → List Bool} {W : Z → Nat}

private theorem raw_timed (hq : Writes s q) : Writes s (fun z => raw (q z)) := by
  have hm := hq.ones
  let m := fun z => (indexOnes.apply false (q z)).length
  let k := fun z => m z + 1
  have hk : Counts s k := hm.add (Counts.constant _ 1)
  have col := Counts.column s k
  have step := (Writes.fixed (rowInput s k) (unary 1)).append
    (Writes.branch (col.equal (hm.row k)) (hq.row k)
      (col.unary.append (Writes.fixed _ [false,false,false])))
  have body := frameWords_writes hk (fun z i =>
    unary 1 ++ (if i.val = m z then q z else unary i.val ++ [false,false,false]))
    (step.eq fun z => by simp [m])
  exact ((hk.unary.append (Writes.fixed _ (unary 0))).append body).map syntacticGraphBits_computes

def complete (q : List Bool) (r : Transcript w) : Transcript w :=
  fun j => (signs q j.val).1 && (!(signs q j.val).2 || r j)

theorem signs_timed {j : Z → Nat} (hq : Writes s q) (hj : Counts s j) :
    Tests s (fun z => (signs (q z) (j z)).1) ∧ Tests s (fun z => (signs (q z) (j z)).2) := by
  have m := hq.ones
  have k := m.add (Counts.constant _ 1)
  have pos := hj.add (k.mul m)
  have bits := raw_timed hq
  exact ⟨bits.bit pos, (bits.drop (k.mul k)).bit pos⟩

theorem complete_timed (hw : Counts s W) (hq : Writes s q)
    (r : ∀ z, Transcript (W z)) (hr : Writes s (fun z => List.ofFn (r z))) :
    Writes s (fun z => List.ofFn (complete (q z) (r z))) := by
  apply Writes.digits hw
  have col := Counts.column s W
  obtain ⟨p, n⟩ := signs_timed (hq.row W) col
  exact p.and (n.not.or (Tests.digit (hr.row W) (fun z => z.2) col))

/-- The mixed variables are the only bits on which a proposed
assignment must agree with any one satisfying assignment. -/
def mixed (p : UnboundedFormula (Fin w)) : Finset (Fin w) :=
  Finset.univ.filter fun j =>
    (formulaPolarity false p j).1 = true ∧ (formulaPolarity false p j).2 = true

def count (q : List Bool) : Nat :=
  match SATQueryCertificate.read q with
  | none => 0
  | some u => (mixed u.formula).card

private theorem improve {k : Nat} (p : UnboundedFormula (Fin k)) (le : k ≤ w)
    (x y : Transcript w) (sat : p.eval (fun i => x (i.castLE le)) = true)
    (agree : ∀ i ∈ mixed p, y (i.castLE le) = x (i.castLE le)) :
    p.eval (fun i => complete (SATQueryCertificate.encode ⟨k,p⟩) y (i.castLE le)) = true := by
  refine formulaPolarity_localLE p _ _ (fun i => ?_) sat
  have both (hp : (formulaPolarity false p i).1 = true)
      (hn : (formulaPolarity false p i).2 = true) :=
    agree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hn⟩)
  simp only [complete, Fin.val_castLE, signs_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro hp hx
    refine ⟨hp, ?_⟩
    cases hn : (formulaPolarity false p i).2
    · exact .inl rfl
    · exact .inr ((both hp hn).trans hx)
  · rintro hn ⟨hp, h⟩
    simpa [hn, both hp hn] using h

def tracked (w : Nat) (q : List Bool) : Finset (Fin w) :=
  Finset.univ.filter fun i => i.val < (indexOnes.apply false q).length ∧
    (signs q i.val).1 = true ∧ (signs q i.val).2 = true

theorem tracked_eq (p : UnboundedFormula (Fin n)) (le : n ≤ w) :
    tracked w (SATQueryCertificate.encode ⟨n,p⟩) =
      (mixed p).image (fun i => i.castLE le) := by
  have hn : (indexOnes.apply false (SATQueryCertificate.encode ⟨n,p⟩)).length = n :=
    (readUnary_some_vals (readUnary_encode n (encodeFormula p))).1
  ext i
  simp only [tracked, hn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hi, ok⟩
    let j : Fin n := ⟨i.val, hi⟩
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← signs_eq p j]
    exact ok
  rintro ⟨j,hj,rfl⟩
  rw [Fin.val_castLE, signs_eq]
  exact ⟨j.isLt, (Finset.mem_filter.mp hj).2⟩

theorem subcube (q : List Bool) (fits : q.length ≤ w) (sat : ∃ x, (paddedCircuit w q).eval x = true) :
    (tracked w q).card = count q ∧ ∀ x, (paddedCircuit w q).eval x = true →
      ∀ r : Transcript w, (∀ i ∈ tracked w q, r i = x i) → (paddedCircuit w q).eval (complete q r) = true := by
  obtain ⟨x, hx⟩ := sat
  cases h : SATQueryCertificate.read q with
  | none => simp [paddedCircuit, h] at hx
  | some u =>
    have le : u.width ≤ w := by
      rw [read_exact h, SATQueryCertificate.encode, List.length_append, unary_length] at fits
      omega
    have eq : tracked w q = (mixed u.formula).image (fun i => i.castLE le) := by
      rw [read_exact h]
      exact tracked_eq u.formula le
    rw [eq]
    constructor
    · rw [count, h]
      exact Finset.card_image_of_injective _ fun i j he => Fin.ext (congrArg (@Fin.val w) he)
    intro y hy r agree
    simp only [paddedCircuit, h, dite_eq_left le, BooleanCircuit.eval_ofFormula,
      UnboundedFormula.rename_inputs_eval] at hy ⊢
    rw [read_exact h]
    exact improve u.formula le y r hy fun i hi => agree _ (Finset.mem_image_of_mem _ hi)

theorem preserves (q : List Bool) (fits : q.length ≤ w) (y : Transcript w)
    (sat : (paddedCircuit w q).eval y = true) :
    (paddedCircuit w q).eval (complete q y) = true := by
  obtain ⟨_, ok⟩ := subcube q fits ⟨y, sat⟩
  exact ok y sat y fun _ _ => rfl

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Polarity
