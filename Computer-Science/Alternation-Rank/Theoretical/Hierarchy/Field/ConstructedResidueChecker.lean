import Theoretical.Hierarchy.Field.ConstructedResidueCheckerModel
import Theoretical.Hierarchy.Field.BinaryResidueCircuit
import Theoretical.Hierarchy.Field.BinarySumCheckField

open scoped BigOperators Polynomial

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit BinarySumCheckField

private theorem coefficient_vectors_nodup (h : Nat) : (coefficientVectors h).Nodup := by
  induction h with
  | zero => simp [coefficientVectors]
  | succ h ih =>
    rw [coefficientVectors, List.nodup_append']
    have hcons (b : ZMod 2) : Function.Injective (Fin.cons (α := fun _ : Fin (h + 1) => ZMod 2) b) := by
      intro x y he
      funext i
      exact congrFun he i.succ
    refine ⟨ih.map (hcons 0), ih.map (hcons 1), ?_⟩
    intro v h0 h1
    obtain ⟨a, _, ha⟩ := List.mem_map.mp h0
    obtain ⟨b, _, hb⟩ := List.mem_map.mp h1
    have he := congrFun (ha.trans hb.symm) 0
    exact zero_ne_one he

private theorem coefficient_vectors_zero_head (h : Nat) :
    ∃ rest : List (Coefficients h), coefficientVectors h = (fun _ => 0) :: rest := by
  induction h with
  | zero =>
    have he : (Fin.elim0 : Fin 0 → ZMod 2) = fun _ => 0 := funext fun i => i.elim0
    exact ⟨[], by rw [coefficientVectors, he]⟩
  | succ h ih =>
    obtain ⟨rest, hr⟩ := ih
    have he : Fin.cons (α := fun _ : Fin (h + 1) => ZMod 2) 0 (fun _ => 0) = fun _ => 0 := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    refine ⟨rest.map (Fin.cons 0) ++ (coefficientVectors h).map (Fin.cons 1), ?_⟩
    conv_lhs => rw [coefficientVectors]; rw (occs := .pos [1]) [hr]
    rw [List.map_cons, List.cons_append, he]

/-- The executable node selection has no repetitions or zero point when
the field is large enough for the requested interpolation. -/
theorem select_nonzero_nodes_spec (h degree : Nat) (hsize : degree + 1 < 2 ^ h) :
    Function.Injective (selectNonzeroNodes h degree) ∧ ∀ i, selectNonzeroNodes h degree i ≠ (fun _ => 0) := by
  obtain ⟨rest, hrest⟩ := coefficient_vectors_zero_head h
  have hnod := coefficient_vectors_nodup h
  rw [hrest, List.nodup_cons] at hnod
  have hcard : (coefficientVectors h).length = 2 ^ h := by simpa only [candidates, List.length_map] using candidates_length h
  rw [hrest, List.length_cons] at hcard
  have hin (i : Fin (degree + 1)) : i.val < rest.length := by have hi := i.isLt; omega
  have he (i : Fin (degree + 1)) : selectNonzeroNodes h degree i = rest[i.val]'(hin i) := by
    simp [selectNonzeroNodes, hrest, List.getElem?_eq_getElem (hin i)]
  constructor
  · intro i j hsame
    rw [he, he] at hsame
    exact Fin.ext ((hnod.2.getElem_inj).mp hsame)
  · intro i heq
    exact hnod.1 (heq ▸ (he i ▸ List.getElem_mem (hin i)))

/-- The parameter-based search always provides a monic irreducible modulus
and all the nonzero, pairwise distinct interpolation points needed by the
checker. -/
theorem checker_modulus_and_nodes (r D : Nat) :
    ∃ modulus : Coefficients (width r D), checkerModulus r D = some modulus ∧
      Irreducible (monicCandidate (width r D) modulus) ∧
      Function.Injective (selectNonzeroNodes (width r D) D) ∧
      ∀ i, quotientValue modulus (selectNonzeroNodes (width r D) D i) ≠ 0 := by
  obtain ⟨modulus, hfind, _, _, hi⟩ := find_monic_irreducible_spec (width r D) (width_pos r D)
  have hsize := enough_elements r D
  rw [card_carrier] at hsize
  have hbound : D + 1 < 2 ^ width r D := by unfold target at hsize; omega
  obtain ⟨huniq, hnz⟩ := select_nonzero_nodes_spec (width r D) D hbound
  refine ⟨modulus, hfind, hi, huniq, fun i he => hnz i ?_⟩
  apply (quotient_value_bijective modulus).injective
  rw [he, quotient_zero]

/-- The fully parameterized executable checker has no missing-modulus
branch, including at zero rounds or zero degree. -/
theorem run_constructed_checker_total (cs : List Constraint) (r : Nat) (candidate : ParityCircuitOracle)
    (history : List (Coefficients (width r (degreeBound cs))))
    (tape : Fin r → Coefficients (width r (degreeBound cs))) (claim : Coefficients (width r (degreeBound cs))) :
    ∃ bit, runConstructedChecker cs r candidate history tape claim = some bit := by
  obtain ⟨modulus, hm, _, _, _⟩ := checker_modulus_and_nodes r (degreeBound cs)
  rw [runConstructedChecker, hm]
  exact ⟨_, rfl⟩

private theorem true_query_prover {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → Coefficients h) (hnodes : Function.Injective nodes)
    (candidate : ParityCircuitOracle)
    (honest : ∀ n (C : BooleanCircuit n), candidate n C =
      (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1))
    (total : Nat) (history : List (Residue modulus)) :
    sampleProver modulus cs nodes (fun past remaining j => queryResidueSample modulus cs candidate past remaining (nodes j))
      e.symm total history = truthPolynomial cs history (total - (history.length + 1)) := by
  let remaining := total - (history.length + 1)
  let fieldNodes (i : Fin (degreeBound cs + 1)) := quotientValue modulus (nodes i)
  have heg : Function.Injective fieldNodes := (quotient_value_bijective modulus).injective.comp hnodes
  have hsample (i : Fin (degreeBound cs + 1)) :
      quotientValue modulus (queryResidueSample modulus cs candidate (history.map e.symm) remaining (nodes i)) =
        (truthPolynomial cs history remaining).eval (fieldNodes i) := by
    rw [← hmap, truth_polynomial_eval]
    rw [query_residue_sample_correct hh e hmap coords hspec cs candidate honest]
    simp [List.map_append, List.map_map, Function.comp_def, fieldNodes, hmap (nodes i)]
  change sampleInterpolation fieldNodes (fun i => quotientValue modulus
    (queryResidueSample modulus cs candidate (history.map e.symm) remaining (nodes i))) =
      truthPolynomial cs history remaining
  simp_rw [hsample]
  exact sample_interpolation_exact fieldNodes heg _ (truth_polynomial_degree cs history remaining)

/-- With correct parity answers and a correct initial claim, the fully
parameterized executable checker accepts every random tape. -/
theorem run_constructed_checker_complete (cs : List Constraint) (r : Nat) (candidate : ParityCircuitOracle)
    (honest : ∀ n (C : BooleanCircuit n), candidate n C =
      (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1))
    (modulus : Coefficients (width r (degreeBound cs))) [Fact (Irreducible (monicCandidate _ modulus))]
    (hmod : checkerModulus r (degreeBound cs) = some modulus)
    (history : List (Coefficients (width r (degreeBound cs))))
    (tape : Fin r → Coefficients (width r (degreeBound cs))) (claim : Coefficients (width r (degreeBound cs)))
    (hclaim : quotientValue modulus claim = SumCheck.partialSum (traceValue cs) (history.map (quotientValue modulus)) r) :
    runConstructedChecker cs r candidate history tape claim = some true := by
  classical
  let h := width r (degreeBound cs)
  let nodes := selectNonzeroNodes h (degreeBound cs)
  have hsize := enough_elements r (degreeBound cs)
  rw [card_carrier] at hsize
  have hbound : degreeBound cs + 1 < 2 ^ h := by dsimp [h]; unfold target at hsize; omega
  have hnodes : Function.Injective nodes := (select_nonzero_nodes_spec h (degreeBound cs) hbound).1
  obtain ⟨e, coords, hmap, hspec⟩ := quotient_coordinates_exist modulus
  have hdecode (x : Coefficients h) : e.symm (quotientValue modulus x) = x := by rw [← hmap, Equiv.symm_apply_apply]
  rw [runConstructedChecker, hmod]
  change some (passesSamples modulus cs nodes
      (fun past remaining j => queryResidueSample modulus cs candidate past remaining (nodes j)) history tape claim) = _
  rw [passes_samples_eq (width_pos r (degreeBound cs)) modulus cs nodes _ e.symm hdecode, hclaim]
  have hp := funext (true_query_prover (width_pos r (degreeBound cs)) modulus e hmap coords hspec cs nodes hnodes
    candidate honest (history.length + r))
  rw [hp]
  congr 1
  simpa only [List.length_map] using arithmetized_sum_check_complete cs (history.map (quotientValue modulus)) r
    (fun i => quotientValue modulus (tape i))

/-- Soundness of the executable checker against arbitrary answers, with
probability taken over the actual fixed-width binary random tape. -/
theorem run_constructed_checker_sound (cs : List Constraint) (r : Nat) (candidate : ParityCircuitOracle)
    (modulus : Coefficients (width r (degreeBound cs))) [Fact (Irreducible (monicCandidate _ modulus))]
    (hmod : checkerModulus r (degreeBound cs) = some modulus)
    (history : List (Coefficients (width r (degreeBound cs)))) (claim : Coefficients (width r (degreeBound cs)))
    (hwrong : quotientValue modulus claim ≠ SumCheck.partialSum (traceValue cs) (history.map (quotientValue modulus)) r) :
    (∑ tape : Fin r → Coefficients (width r (degreeBound cs)), uniformPrior _ tape *
      ((indicator (runConstructedChecker cs r candidate history tape claim = some true) 1 : Nat) : ℝ)) ≤ 1 / 4 := by
  classical
  let h := width r (degreeBound cs)
  let nodes := selectNonzeroNodes h (degreeBound cs)
  obtain ⟨e, _, hmap, _⟩ := quotient_coordinates_exist modulus
  let : Fintype (Residue modulus) := Fintype.ofEquiv (Coefficients h) e
  have hdecode (x : Coefficients h) : e.symm (quotientValue modulus x) = x := by rw [← hmap, Equiv.symm_apply_apply]
  let packTape : (Fin r → Coefficients h) ≃ (Fin r → Residue modulus) := Equiv.piCongrRight (fun _ => e)
  let prover := sampleProver modulus cs nodes
    (fun past remaining j => queryResidueSample modulus cs candidate past remaining (nodes j)) e.symm (history.length + r)
  let check (tape : Fin r → Residue modulus) := SumCheck.passes (traceValue cs) prover (degreeBound cs)
    (history.map (quotientValue modulus)) tape (quotientValue modulus claim)
  have hmodel (tape : Fin r → Coefficients h) :
      runConstructedChecker cs r candidate history tape claim = some (check (packTape tape)) := by
    rw [runConstructedChecker, hmod]
    change some (passesSamples modulus cs nodes
      (fun past remaining j => queryResidueSample modulus cs candidate past remaining (nodes j)) history tape claim) = _
    rw [passes_samples_eq (width_pos r (degreeBound cs)) modulus cs nodes _ e.symm hdecode]
    have he : (fun i => quotientValue modulus (tape i)) = packTape tape := funext (fun i => (hmap _).symm)
    rw [he]
  have hcount : (∑ tape : Fin r → Coefficients h, uniformPrior _ tape *
      ((indicator (runConstructedChecker cs r candidate history tape claim = some true) 1 : Nat) : ℝ)) =
      ∑ tape : Fin r → Residue modulus, uniformPrior _ tape * ((indicator (check tape = true) 1 : Nat) : ℝ) := by
    rw [← Equiv.sum_comp packTape (fun tape => uniformPrior _ tape * ((indicator (check tape = true) 1 : Nat) : ℝ))]
    apply Finset.sum_congr rfl
    intro tape _
    simp only [hmodel, Option.some.injEq, uniformPrior, Fintype.card_congr packTape]
  rw [hcount]
  refine (arithmetized_sum_check_sound cs (history.map (quotientValue modulus)) r prover (quotientValue modulus claim)
    hwrong).trans ?_
  have hcard : Fintype.card (Residue modulus) = 2 ^ h := by rw [← Fintype.card_congr e]; simp [h]
  have hsize := enough_elements r (degreeBound cs)
  rw [card_carrier] at hsize
  have hle : 4 * r * degreeBound cs ≤ Fintype.card (Residue modulus) := by
    unfold target at hsize
    rw [hcard]
    dsimp [h]
    omega
  have hpos : (0 : ℝ) < Fintype.card (Residue modulus) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hpos).mpr
  have hc : (4 : ℝ) * r * degreeBound cs ≤ Fintype.card (Residue modulus) := by exact_mod_cast hle
  linarith only [hc]

end NPOracle.BinaryResidue
