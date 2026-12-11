import Theoretical.Hierarchy.Field.LocalArithmetizationModel
import Theoretical.Hierarchy.Field.SumCheck
import Mathlib.Algebra.CharP.Defs

open scoped BigOperators Polynomial

namespace NPOracle.LocalArithmetization

theorem local_extension_bool {R : Type} [CommRing R] {k : Nat}
    (table : (Fin k → Bool) → Bool) (v : Fin k → Bool) :
    localExtension table (fun i => bit (R := R) (v i)) = bit (table v) := by
  classical
  unfold localExtension
  rw [Finset.sum_eq_single v]
  · have hp : (∏ i : Fin k, (if v i then bit (R := R) (v i) else 1 - bit (v i))) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      cases v i <;> simp [bit]
    rw [hp]
    rfl
  · intro w _ hw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
      by_contra! h
      exact hw (funext h)
    have hprod : (∏ i, (if w i then bit (R := R) (v i) else 1 - bit (v i))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hwi : w i <;> cases hvi : v i <;> simp_all [bit]
    simp [hprod]
  · simp

private theorem bit_getElem? {R : Type} [CommRing R] (xs : List Bool) (i : Nat) :
    (xs.map (bit (R := R)))[i]?.getD 0 = bit (xs[i]?.getD false) := by
  rw [List.getElem?_map]
  cases xs[i]? <;> rfl

theorem trace_value_bool {R : Type} [CommRing R] (cs : List Constraint) (xs : List Bool) :
    traceValue cs (xs.map (bit (R := R))) = bit (traceAccepted cs xs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : gateValue c (xs.map (bit (R := R))) = bit (c.valid (fun j => xs[c.wire j]?.getD false)) := by
      unfold gateValue
      simp_rw [bit_getElem?]
      exact local_extension_bool c.valid _
    change gateValue c (xs.map (bit (R := R))) * traceValue cs (xs.map bit) =
      bit (c.valid (fun j => xs[c.wire j]?.getD false) && traceAccepted cs xs)
    rw [hc, ih]
    cases c.valid (fun j => xs[c.wire j]?.getD false) <;> cases traceAccepted cs xs <;> simp [bit]

private theorem local_extension_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {k : Nat} (table : (Fin k → Bool) → Bool) (x : Fin k → R) :
    f (localExtension table x) = localExtension table (fun i => f (x i)) := by
  simp only [localExtension, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  cases table b
  · simp
  · simp only [ite_true, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    cases b i <;> simp

theorem trace_value_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (cs : List Constraint) (xs : List R) :
    f (traceValue cs xs) = traceValue cs (xs.map f) := by
  unfold traceValue
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  change f (gateValue c xs) = gateValue c (xs.map f)
  rw [gateValue, local_extension_map, gateValue]
  congr 1
  funext j
  rw [List.getElem?_map]
  cases xs[c.wire j]? <;> simp

theorem boolean_tail_sum_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (A : List R → R) (B : List S → S)
    (h : ∀ xs, f (A xs) = B (xs.map f)) (xs : List R) (r : Nat) :
    f (booleanTailSum A xs r) = booleanTailSum B (xs.map f) r := by
  induction r generalizing xs with
  | zero => exact h xs
  | succ r ih => simp [booleanTailSum, ih]

theorem boolean_tail_sum_eq_partial {F : Type} [Field F] (f : List F → F)
    (history : List F) (r : Nat) :
    booleanTailSum f history r = SumCheck.partialSum f history r := by
  induction r generalizing history with
  | zero => rfl
  | succ r ih => simp [booleanTailSum, SumCheck.partialSum, ih]

/-- Each explicit gate product supplies the true sum-check messages
at every field history, including those produced by a false prover. -/
theorem truth_polynomial_eval {F : Type} [Field F] (cs : List Constraint) (history : List F)
    (r : Nat) (z : F) :
    (truthPolynomial cs history r).eval z =
      SumCheck.partialSum (traceValue cs) (history ++ [z]) r := by
  let f := Polynomial.evalRingHom z
  have hmap := boolean_tail_sum_map f (traceValue cs) (traceValue cs)
    (trace_value_map f cs) (history.map Polynomial.C ++ [Polynomial.X]) r
  change f (booleanTailSum (traceValue cs) (history.map Polynomial.C ++ [Polynomial.X]) r) = _
  rw [hmap, boolean_tail_sum_eq_partial]
  simp [f, List.map_map, Function.comp_def]

private theorem local_extension_degree {F : Type} [Field F] {k : Nat}
    (table : (Fin k → Bool) → Bool) (x : Fin k → F[X])
    (hx : ∀ i, (x i).natDegree ≤ 1) :
    (localExtension table x).natDegree ≤ k := by
  unfold localExtension
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro v _
  cases table v
  · simp
  · simp only [ite_true]
    apply (Polynomial.natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin k, (1 : Nat) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : v i = true
        · simpa only [hi, ite_true] using hx i
        · rw [ite_eq_right hi]
          exact (Polynomial.natDegree_sub_le (1 : F[X]) (x i)).trans (max_le (by simp) (hx i))
      _ = _ := by simp

private theorem trace_value_degree {F : Type} [Field F] (cs : List Constraint) (xs : List F[X])
    (hx : ∀ x ∈ xs, x.natDegree ≤ 1) : (traceValue cs xs).natDegree ≤ degreeBound cs := by
  have hget (i : Nat) : (xs[i]?.getD 0).natDegree ≤ 1 := by
    cases he : xs[i]? with
    | none => simp
    | some x =>
      have hx' : x ∈ xs := List.mem_of_getElem? he
      simpa only [he, Option.getD_some] using hx x hx'
  induction cs with
  | nil => simp [traceValue, degreeBound]
  | cons c cs ih =>
    change (gateValue c xs * traceValue cs xs).natDegree ≤ c.arity + degreeBound cs
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (local_extension_degree c.valid _ fun j => hget (c.wire j)) ih)

theorem tail_polynomial_degree {F : Type} [Field F] (cs : List Constraint)
    (xs : List F[X]) (r : Nat) (hx : ∀ x ∈ xs, x.natDegree ≤ 1) :
    (booleanTailSum (traceValue cs) xs r).natDegree ≤ degreeBound cs := by
  induction r generalizing xs with
  | zero => exact trace_value_degree cs xs hx
  | succ r ih =>
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply ih
      intro x hx'
      rcases List.mem_append.mp hx' with h | h
      · exact hx x h
      · have h' : x = 0 := List.mem_singleton.mp h
        simp [h']
    · apply ih
      intro x hx'
      rcases List.mem_append.mp hx' with h | h
      · exact hx x h
      · have h' : x = 1 := List.mem_singleton.mp h
        simp [h']

/-- Degree is bounded by total local arity, with no substitution growth
through the topology of the verified circuit. -/
theorem truth_polynomial_degree {F : Type} [Field F] (cs : List Constraint)
    (history : List F) (r : Nat) : (truthPolynomial cs history r).natDegree ≤ degreeBound cs := by
  apply tail_polynomial_degree
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    simp
  · have h' : p = Polynomial.X := List.mem_singleton.mp h
    simp [h']

/-- On Boolean input, the partial sum computes the number of accepting
completions, interpreted in the coefficient field. -/
theorem partial_sum_cast_accepting_count {F : Type} [Field F] (cs : List Constraint)
    (history : List Bool) (r : Nat) :
    SumCheck.partialSum (traceValue cs) (history.map (bit (R := F))) r =
      (acceptedTailCount cs history r : F) := by
  induction r generalizing history with
  | zero =>
    rw [SumCheck.partialSum, trace_value_bool, acceptedTailCount]
    cases traceAccepted cs history <;> simp [bit]
  | succ r ih =>
    have hfalse : List.map (bit (R := F)) history ++ [0] = (history ++ [false]).map bit := by simp [bit]
    have htrue : List.map (bit (R := F)) history ++ [1] = (history ++ [true]).map bit := by simp [bit]
    rw [SumCheck.partialSum, hfalse, htrue, ih, ih, acceptedTailCount, Nat.cast_add]

theorem partial_sum_accepting_parity {F : Type} [Field F] [CharP F 2] (cs : List Constraint)
    (history : List Bool) (r : Nat) :
    SumCheck.partialSum (traceValue cs) (history.map (bit (R := F))) r =
      bit (acceptedTailCount cs history r % 2 == 1) := by
  rw [partial_sum_cast_accepting_count, CharP.cast_eq_mod F 2]
  have hmod : acceptedTailCount cs history r % 2 = 0 ∨ acceptedTailCount cs history r % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h, bit]

/-- An honest prover generated from the local product passes every challenge. -/
theorem arithmetized_sum_check_complete {F : Type} [Field F] [DecidableEq F]
    (cs : List Constraint) (history : List F) (r : Nat) (tape : Fin r → F) :
    SumCheck.passes (traceValue cs)
      (fun h => truthPolynomial cs h (history.length + r - (h.length + 1)))
      (degreeBound cs) history tape (SumCheck.partialSum (traceValue cs) history r) = true :=
  SumCheck.honest_sum_check (traceValue cs) (degreeBound cs) (history.length + r)
    (truthPolynomial cs) (truth_polynomial_degree cs) (truth_polynomial_eval cs) history tape rfl

/-- Against an arbitrary adaptive prover, the explicitly arithmetized
product rejects a false initial claim except with the sum-check error bound. -/
theorem arithmetized_sum_check_sound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (cs : List Constraint) (history : List F) (r : Nat) (prover : List F → F[X]) (claim : F)
    (hwrong : claim ≠ SumCheck.partialSum (traceValue cs) history r) :
    (∑ tape : Fin r → F, uniformPrior _ tape *
      ((indicator (SumCheck.passes (traceValue cs) prover (degreeBound cs) history tape claim = true) 1 : Nat) : ℝ)) ≤
      (r : ℝ) * degreeBound cs / Fintype.card F :=
  SumCheck.adaptive_sum_check_sound (traceValue cs) prover (degreeBound cs)
    (truthPolynomial cs) (truth_polynomial_degree cs) (truth_polynomial_eval cs)
    history r claim hwrong

end NPOracle.LocalArithmetization
