import Theoretical.Hierarchy.Advice.RawParityAffineAdviceModel
import Theoretical.Hierarchy.Advice.RawParityAffineMarginal
import Theoretical.Hierarchy.Advice.BatchSATCertificate

open scoped BigOperators

namespace NPOracle.RawParityWitnessVerifierTM

open BinaryResidue BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit BatchAdvice

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

private theorem count_union {Tape I : Type} [Fintype Tape] [Fintype I] (bad : I → Tape → Prop) :
    eventCount Tape (fun tape => ∃ i, bad i tape) ≤ ∑ i, eventCount Tape (bad i) := by
  classical
  let part (i : I) := @Finset.filter Tape (bad i) (fun _ => Classical.propDecidable _) Finset.univ
  have h : @Finset.filter Tape (fun tape => ∃ i, bad i tape) (fun _ => Classical.propDecidable _) Finset.univ =
      Finset.univ.biUnion part := by
    ext tape
    simp [part]
  unfold eventCount
  rw [h]
  exact Finset.card_biUnion_le

theorem point_sat_response_error_local {h w q : Nat} {Tape : Type} [Fintype Tape] (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)] (hh : 0 < h)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (sim : ParityBatchSimulator Tape w q) (errors : Nat) (point : Fin n → Residue modulus)
    (herror : ∀ i, let word := parityPointQuery n modulus (fun j => e.symm (point j)) i
      eventCount Tape (fun tape =>
        sim.output word tape (fun slot => circuitSATBit (sim.query word tape slot)) ≠ wordCircuitParity word) ≤ errors) :
    eventCount Tape (fun tape =>
      pointSATResponse n modulus e sim point tape (fun slot => circuitSATBit (pointSATQueries n modulus e sim point tape slot)) ≠
        inputValue (parityConstraints n) (parityTailWidth n) point) ≤ h * errors := by
  let code (j : Fin n) := e.symm (point j)
  let ask (i : Fin h) := parityPointQuery n modulus code i
  let bad (i : Fin h) (tape : Tape) :=
    sim.output (ask i) tape (fun slot => circuitSATBit (sim.query (ask i) tape slot)) ≠ wordCircuitParity (ask i)
  refine (eventCount_mono (fun tape hbad => ?_)).trans ((count_union bad).trans ?_)
  · by_contra! hgood
    have hall : pointSATResponse n modulus e sim point tape
        (fun slot => circuitSATBit (pointSATQueries n modulus e sim point tape slot)) =
          inputValue (parityConstraints n) (parityTailWidth n) point := by
      have hresp (i : Fin h) :
          sim.output (ask i) tape (fun slot => circuitSATBit (pointSATQueries n modulus e sim point tape (finProdFinEquiv (i, slot)))) =
            wordCircuitParity (ask i) := by
        simpa only [pointSATQueries, Equiv.symm_apply_apply] using (not_ne_iff.mp (hgood i))
      have hf := parity_point_query_recovers modulus hh e he coords hspec n code
      have hpoint : (fun j => e (code j)) = point := funext fun j => e.apply_symm_apply (point j)
      rw [hpoint] at hf
      have heq := congrArg (fun out => e (unpackParityPoint out)) (funext hresp)
      exact heq.trans hf
    exact hbad hall
  · exact (Finset.sum_le_sum (fun i _ => herror i)).trans_eq (by simp)

theorem point_sat_response_error {h w q : Nat} {Tape : Type} [Fintype Tape] (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)] (hh : 0 < h)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (sim : ParityBatchSimulator Tape w q) (errors : Nat)
    (herror : ∀ word, eventCount Tape (fun tape =>
      sim.output word tape (fun slot => circuitSATBit (sim.query word tape slot)) ≠ wordCircuitParity word) ≤ errors)
    (point : Fin n → Residue modulus) :
    eventCount Tape (fun tape =>
      pointSATResponse n modulus e sim point tape (fun slot => circuitSATBit (pointSATQueries n modulus e sim point tape slot)) ≠
        inputValue (parityConstraints n) (parityTailWidth n) point) ≤ h * errors :=
  point_sat_response_error_local n modulus hh e he coords hspec sim errors point (fun _ => herror _)

private theorem boolean_input_parity {F : Type} [Field F] [CharP F 2] [DecidableEq F] {n : Nat}
    (x : Transcript n) :
    decide (inputValue (parityConstraints n) (parityTailWidth n) (fun i => bit (R := F) (x i)) = 1) =
      wordCircuitParity (List.ofFn x) := by
  have h := fixed_topology_parity_extension (F := F) (List.ofFn x)
  rw [List.ofFn_get] at h
  have hsrc : List.ofFn (fun i => bit (R := F) (x i)) = (List.ofFn x).map (bit (R := F)) := by
    change List.ofFn (bit (R := F) ∘ x) = _
    exact List.map_ofFn.symm
  have he : inputValue (parityConstraints n) (parityTailWidth n) (fun i => bit (R := F) (x i)) =
      bit (wordCircuitParity (List.ofFn x)) := by
    unfold inputValue parityConstraints parityTailWidth
    rw [hsrc]
    let value (length : Nat) := SumCheck.partialSum (traceValue (parityGateCircuit length).constraints)
      ((List.ofFn x).map (bit (R := F))) (length + (parityGateCircuit length).gateCount)
    have hlen : (List.ofFn x).length = n := List.length_ofFn
    exact (congrArg value hlen).symm.trans h
  rw [he]
  cases wordCircuitParity (List.ofFn x) <;> simp [bit]

/-- Under bounded-error single-batch SAT simulation, one fixed direction
and tape list and one YES threshold give genuine SAT-assignment
certificates for both raw parity answers at the chosen input length. -/
theorem parity_affine_sat_advice_local {h w q : Nat} {Tape : Type} [Fintype Tape] [Nonempty Tape] (n : Nat)
    (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))]
    [Fintype (Residue modulus)] [DecidableEq (Residue modulus)] (hh : 0 < h) (hq : 0 < q)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Residue modulus)
    (hnodes : Function.Injective nodes) (hnonzero : ∀ j, nodes j ≠ 0)
    (sim : ParityBatchSimulator Tape w q) (errors : Nat)
    (herror : ∀ (point : Fin n → Residue modulus) i,
      let word := parityPointQuery n modulus (fun j => e.symm (point j)) i
      eventCount Tape (fun tape =>
        sim.output word tape (fun slot => circuitSATBit (sim.query word tape slot)) ≠ wordCircuitParity word) ≤ errors)
    (hbudget : 100 * (degreeBound (parityConstraints n) + 1) * (h * errors) ≤ Fintype.card Tape) :
    let k := adviceTapeCount n ((degreeBound (parityConstraints n) + 1) * (h * q))
    let query := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATQueries n modulus e sim
    let respond := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATResponse n modulus e sim
    let readBit (value : Residue modulus) : Bool := decide (value = 1)
    ∃ (tapes : Fin k → ((Fin n → Residue modulus) × Tape)) (threshold : Nat), ∀ (x : Transcript n) guess,
      (∃ mask assignments,
        checkSATCertificates (fun j => affineBatchQueries nodes query (fun i => bit (x i)) (tapes j))
          (fun j => affineBatchOut nodes respond readBit (fun i => bit (x i)) (tapes j)) threshold guess mask assignments = true) ↔
      guess = wordCircuitParity (List.ofFn x) := by
  let : CharP (Residue modulus) 2 := ((AdjoinRoot.of (monicCandidate _ modulus)).charP_iff_charP 2).mp inferInstance
  let cs := parityConstraints n
  let query := fun (_ : Fin (degreeBound cs + 1)) => pointSATQueries n modulus e sim
  let respond := fun (_ : Fin (degreeBound cs + 1)) => pointSATResponse n modulus e sim
  let readBit (value : Residue modulus) : Bool := decide (value = 1)
  have hcard : Fintype.card (Transcript n) ≤ 2 ^ n := by simp [Transcript]
  obtain ⟨tapes, threshold, hcorrect⟩ := affine_batch_sat_certificate n (h * q) (Nat.mul_pos hh hq) hcard
    cs (parityTailWidth n) (fun (x : Transcript n) i => bit (x i)) nodes hnodes hnonzero query respond readBit (h * errors)
    (fun _ point => point_sat_response_error_local n modulus hh e he coords hspec sim errors point (herror point)) hbudget
  refine ⟨tapes, threshold, fun x guess => ?_⟩
  exact (hcorrect x guess).trans (iff_of_eq (congrArg (guess = ·) (boolean_input_parity (F := Residue modulus) x)))

theorem parity_affine_sat_advice {h w q : Nat} {Tape : Type} [Fintype Tape] [Nonempty Tape] (n : Nat)
    (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))]
    [Fintype (Residue modulus)] [DecidableEq (Residue modulus)] (hh : 0 < h) (hq : 0 < q)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Residue modulus)
    (hnodes : Function.Injective nodes) (hnonzero : ∀ j, nodes j ≠ 0)
    (sim : ParityBatchSimulator Tape w q) (errors : Nat)
    (herror : ∀ word, eventCount Tape (fun tape =>
      sim.output word tape (fun slot => circuitSATBit (sim.query word tape slot)) ≠ wordCircuitParity word) ≤ errors)
    (hbudget : 100 * (degreeBound (parityConstraints n) + 1) * (h * errors) ≤ Fintype.card Tape) :
    let k := adviceTapeCount n ((degreeBound (parityConstraints n) + 1) * (h * q))
    let query := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATQueries n modulus e sim
    let respond := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATResponse n modulus e sim
    let readBit (value : Residue modulus) : Bool := decide (value = 1)
    ∃ (tapes : Fin k → ((Fin n → Residue modulus) × Tape)) (threshold : Nat), ∀ (x : Transcript n) guess,
      (∃ mask assignments,
        checkSATCertificates (fun j => affineBatchQueries nodes query (fun i => bit (x i)) (tapes j))
          (fun j => affineBatchOut nodes respond readBit (fun i => bit (x i)) (tapes j)) threshold guess mask assignments = true) ↔
      guess = wordCircuitParity (List.ofFn x) :=
  parity_affine_sat_advice_local n modulus hh hq e he coords hspec nodes hnodes hnonzero sim errors
    (fun _ _ => herror _) hbudget

end NPOracle.RawParityWitnessVerifierTM
