import Theoretical.Hierarchy.Field.AffineLocalArithmetizationModel
import Theoretical.Hierarchy.Field.CoordinateSumCheck
import Theoretical.Hierarchy.Field.AffineSamples

open scoped BigOperators Polynomial

namespace NPOracle.LocalArithmetization

theorem input_line_degree {F : Type} [Field F] {n : Nat}
    (cs : List Constraint) (witnessSlots : Nat) (x direction : Fin n → F) :
    (inputLinePolynomial cs witnessSlots x direction).natDegree ≤ degreeBound cs := by
  apply tail_polynomial_degree
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  apply Polynomial.natDegree_add_le_of_degree_le (by simp)
  exact Polynomial.natDegree_mul_le.trans (by simp)

theorem input_line_eval {F : Type} [Field F] {n : Nat}
    (cs : List Constraint) (witnessSlots : Nat) (x direction : Fin n → F) (t : F) :
    (inputLinePolynomial cs witnessSlots x direction).eval t =
      inputValue cs witnessSlots (fun i => x i + t * direction i) := by
  let f := Polynomial.evalRingHom t
  change f (booleanTailSum (traceValue cs) _ witnessSlots) = _
  rw [boolean_tail_sum_map f _ _ (trace_value_map f cs), boolean_tail_sum_eq_partial, List.map_ofFn]
  simp [inputValue, f, Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext i
  ring

/-- Correct values at D+1 distinct points recover the low-degree input value
by interpolation along every direction. -/
theorem affine_reconstruction_exact {F Tape : Type} [Field F] {n : Nat}
    (cs : List Constraint) (witnessSlots : Nat)
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (response : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → F)
    (x direction : Fin n → F) (tape : Tape)
    (hsamples : ∀ j, response j (fun i => x i + nodes j * direction i) tape =
      inputValue cs witnessSlots (fun i => x i + nodes j * direction i)) :
    recoverFromLine nodes response x direction tape = inputValue cs witnessSlots x := by
  unfold recoverFromLine
  simp_rw [hsamples, ← input_line_eval cs witnessSlots x direction]
  rw [sample_interpolation_exact nodes hnodes _ (input_line_degree cs witnessSlots x direction),
    input_line_eval]
  simp

/-- Every nonzero sample and its independent tape have a distribution
independent of the original input, even after a fixed query generator. -/
theorem affine_query_marginal {F Tape Q : Type} [Field F] [Fintype F] [Fintype Tape]
    {n : Nat} (x : Fin n → F) (t : F) (ht : t ≠ 0)
    (query : (Fin n → F) → Tape → Q) (event : Q → Prop) :
    eventCount ((Fin n → F) × Tape) (fun sample =>
      event (query (fun i => x i + t * sample.1 i) sample.2)) =
      eventCount ((Fin n → F) × Tape) (fun sample => event (query sample.1 sample.2)) := by
  let e := Equiv.prodCongr (AffineSamples.linePoint x t ht) (Equiv.refl Tape)
  have he : {s : (Fin n → F) × Tape // event (query (fun i => x i + t * s.1 i) s.2)} ≃
      {s : (Fin n → F) × Tape // event (query s.1 s.2)} :=
    { toFun s := ⟨e s.val, s.property⟩
      invFun s := ⟨e.symm s.val, by
        change event (query (e (e.symm s.val)).1 (e (e.symm s.val)).2)
        rw [e.apply_symm_apply]
        exact s.property⟩
      left_inv s := Subtype.ext (e.symm_apply_apply s.val)
      right_inv s := Subtype.ext (e.apply_symm_apply s.val) }
  rw [eventCount_card, eventCount_card, Nat.card_congr he]

private theorem event_count_sum {A : Type} [Fintype A] (event : A → Prop) :
    eventCount A event = ∑ i : A, @ite Nat (event i) (Classical.propDecidable _) 1 0 := by
  classical
  unfold eventCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem event_count_product {A B : Type} [Fintype A] [Fintype B]
    (event : A → B → Prop) :
    eventCount (A × B) (fun s => event s.1 s.2) = ∑ a : A, eventCount B (event a) := by
  classical
  simp only [event_count_sum, Fintype.sum_prod_type]

private theorem event_count_finite_union {A I : Type} [Fintype A] [Fintype I]
    (event : I → A → Prop) : eventCount A (fun a => ∃ i, event i a) ≤ ∑ i, eventCount A (event i) := by
  classical
  have h : @Finset.filter A (fun a => ∃ i, event i a) (fun _ => Classical.propDecidable _) Finset.univ =
      (Finset.univ : Finset I).biUnion
        (fun i => @Finset.filter A (event i) (fun _ => Classical.propDecidable _) Finset.univ) := by
    ext a
    simp
  unfold eventCount
  rw [h]
  exact Finset.card_biUnion_le

/-- The self-reduction's error is at most the sum of the per-point errors.
The responses may share tapes across positions, since the argument needs
only each individual direction-and-tape marginal. -/
theorem affine_reconstruction_error {F Tape : Type} [Field F] [Fintype F] [Fintype Tape]
    {n : Nat} (cs : List Constraint) (witnessSlots : Nat)
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (hnonzero : ∀ j, nodes j ≠ 0)
    (response : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → F)
    (errors : Nat)
    (herror : ∀ j u, eventCount Tape (fun tape => response j u tape ≠ inputValue cs witnessSlots u) ≤ errors)
    (x : Fin n → F) :
    eventCount ((Fin n → F) × Tape) (fun sample =>
      recoverFromLine nodes response x sample.1 sample.2 ≠ inputValue cs witnessSlots x) ≤
      (degreeBound cs + 1) * Fintype.card (Fin n → F) * errors := by
  classical
  let bad (j : Fin (degreeBound cs + 1)) (s : (Fin n → F) × Tape) :=
    response j (fun i => x i + nodes j * s.1 i) s.2 ≠
      inputValue cs witnessSlots (fun i => x i + nodes j * s.1 i)
  have hbad (j : Fin (degreeBound cs + 1)) :
      eventCount ((Fin n → F) × Tape) (bad j) ≤ Fintype.card (Fin n → F) * errors := by
    let query (u : Fin n → F) tape := (response j u tape, inputValue cs witnessSlots u)
    have h := affine_query_marginal x (nodes j) (hnonzero j) query (fun p => p.1 ≠ p.2)
    change eventCount _ (bad j) = eventCount ((Fin n → F) × Tape)
      (fun s => response j s.1 s.2 ≠ inputValue cs witnessSlots s.1) at h
    rw [h, event_count_product (fun u tape => response j u tape ≠ inputValue cs witnessSlots u)]
    exact (Finset.sum_le_sum fun u _ => herror j u).trans_eq (by simp [Nat.mul_comm])
  have hcover (s : (Fin n → F) × Tape)
      (hneq : recoverFromLine nodes response x s.1 s.2 ≠ inputValue cs witnessSlots x) : ∃ j, bad j s := by
    by_contra! h
    exact hneq (affine_reconstruction_exact cs witnessSlots nodes hnodes response x s.1 s.2
      (fun j => Classical.byContradiction (h j)))
  calc
    _ ≤ eventCount ((Fin n → F) × Tape) (fun s => ∃ j, bad j s) := eventCount_mono hcover
    _ ≤ ∑ j, eventCount ((Fin n → F) × Tape) (bad j) := event_count_finite_union bad
    _ ≤ ∑ _ : Fin (degreeBound cs + 1), Fintype.card (Fin n → F) * errors :=
      Finset.sum_le_sum fun j _ => hbad j
    _ = _ := by simp [Nat.mul_assoc, Nat.mul_comm]

end NPOracle.LocalArithmetization
