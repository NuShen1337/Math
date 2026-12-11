import Theoretical.Hierarchy.Field.CoordinateSumCheckModel
import Theoretical.Hierarchy.Field.LocalArithmetization

open scoped BigOperators Polynomial

namespace NPOracle.LocalArithmetization

/-- Evaluation of an individual coordinate is a Boolean acceptance test,
and the coordinate of the partial sum is the parity of its accepting completions. -/
theorem coordinate_tail_is_parity {F : Type} [Field F] (coord : F →+ ZMod 2)
    (cs : List Constraint) (history : List F) (r : Nat) :
    coord (SumCheck.partialSum (traceValue cs) history r) =
      bit (coordinateTailCount coord cs history r % 2 == 1) := by
  have hcount (h : List F) (n : Nat) :
      coord (SumCheck.partialSum (traceValue cs) h n) = (coordinateTailCount coord cs h n : ZMod 2) := by
    induction n generalizing h with
    | zero => exact (ZMod.natCast_zmod_val (coord (traceValue cs h))).symm
    | succ n ih => simp [SumCheck.partialSum, coordinateTailCount, ih]
  rw [hcount, CharP.cast_eq_mod (ZMod 2) 2]
  have hp : coordinateTailCount coord cs history r % 2 = 0 ∨
      coordinateTailCount coord cs history r % 2 = 1 := by omega
  rcases hp with hp | hp <;> simp [hp, bit]

theorem coordinate_leaf_accepts_zero_or_one {F : Type} [Field F] (coord : F →+ ZMod 2)
    (cs : List Constraint) (history : List F) :
    coordinateTailCount coord cs history 0 ≤ 1 :=
  Nat.le_of_lt_succ (ZMod.val_lt (coord (traceValue cs history)))

private theorem interpolation_basis_degree {F : Type} [Field F] {D : Nat}
    (nodes : Fin (D + 1) → F) (i : Fin (D + 1)) :
    (∏ j ∈ Finset.univ.erase i,
      Polynomial.C ((nodes i - nodes j)⁻¹) * (Polynomial.X - Polynomial.C (nodes j))).natDegree ≤ D := by
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, (1 : Nat) := by
      apply Finset.sum_le_sum
      intro j _
      apply Polynomial.natDegree_mul_le.trans
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    _ = D := by simp

theorem sample_interpolation_degree {F : Type} [Field F] {D : Nat}
    (nodes samples : Fin (D + 1) → F) : (sampleInterpolation nodes samples).natDegree ≤ D := by
  unfold sampleInterpolation
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add]
  exact interpolation_basis_degree nodes i

theorem sample_interpolation_nodes {F : Type} [Field F] {D : Nat}
    (nodes samples : Fin (D + 1) → F) (hnodes : Function.Injective nodes) (i : Fin (D + 1)) :
    (sampleInterpolation nodes samples).eval (nodes i) = samples i := by
  classical
  unfold sampleInterpolation
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    have hp : (∏ j ∈ Finset.univ.erase i, (nodes i - nodes j)⁻¹ * (nodes i - nodes j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hne := (Finset.mem_erase.mp hj).1
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (fun h => hne (hnodes h).symm))
    rw [hp, mul_one]
  · intro j _ hji
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ _⟩
    rw [Finset.prod_eq_zero hi (by simp), mul_zero]
  · simp

private theorem polynomial_eq_of_nodes {F : Type} [Field F] {D : Nat}
    (nodes : Fin (D + 1) → F) (hnodes : Function.Injective nodes)
    (p q : F[X]) (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (heval : ∀ i, p.eval (nodes i) = q.eval (nodes i)) : p = q := by
  classical
  by_contra hne
  let d := p - q
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hsub : Finset.univ.image nodes ⊆ d.roots.toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    simp [d, Polynomial.mem_roots hd, Polynomial.IsRoot.def, heval]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hnodes, Finset.card_univ, Fintype.card_fin] at hc
  have hr := (Multiset.toFinset_card_le d.roots).trans ((Polynomial.card_roots' d).trans
    ((Polynomial.natDegree_sub_le p q).trans (max_le hp hq)))
  omega

theorem sample_interpolation_exact {F : Type} [Field F] {D : Nat}
    (nodes : Fin (D + 1) → F) (hnodes : Function.Injective nodes)
    (p : F[X]) (hp : p.natDegree ≤ D) :
    sampleInterpolation nodes (fun i => p.eval (nodes i)) = p :=
  polynomial_eq_of_nodes nodes hnodes _ _ (sample_interpolation_degree _ _) hp
    (sample_interpolation_nodes _ _ hnodes)

private theorem coordinate_prover_exact {F I : Type} [Field F] [Module (ZMod 2) F] [Fintype I]
    (cs : List Constraint) (basis : Module.Basis I (ZMod 2) F)
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (queryBit : List F → Nat → F → I → Bool) (total : Nat)
    (hquery : ∀ h r z i, queryBit h r z i =
      (coordinateTailCount (basis.coord i).toAddMonoidHom cs (h ++ [z]) r % 2 == 1))
    (history : List F) :
    coordinateProver basis nodes queryBit total history =
      truthPolynomial cs history (total - (history.length + 1)) := by
  unfold coordinateProver
  have hsample (j : Fin (degreeBound cs + 1)) :
      (∑ i, bit (R := ZMod 2) (queryBit history (total - (history.length + 1)) (nodes j) i) • basis i) =
      (truthPolynomial cs history (total - (history.length + 1))).eval (nodes j) := by
    rw [truth_polynomial_eval]
    simp_rw [hquery, ← coordinate_tail_is_parity]
    exact basis.sum_repr _
  simp_rw [hsample]
  exact sample_interpolation_exact nodes hnodes _ (truth_polynomial_degree cs _ _)

/-- A candidate oracle answering the coordinate parity predicates generates
honest interpolation messages, so a correct initial claim always passes. -/
theorem coordinate_checker_complete {F I : Type} [Field F] [DecidableEq F]
    [Module (ZMod 2) F] [Fintype I] (cs : List Constraint) (basis : Module.Basis I (ZMod 2) F)
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (queryBit : List F → Nat → F → I → Bool)
    (hquery : ∀ h r z i, queryBit h r z i =
      (coordinateTailCount (basis.coord i).toAddMonoidHom cs (h ++ [z]) r % 2 == 1))
    (history : List F) (r : Nat) (tape : Fin r → F) :
    SumCheck.passes (traceValue cs)
      (coordinateProver basis nodes queryBit (history.length + r)) (degreeBound cs)
      history tape (SumCheck.partialSum (traceValue cs) history r) = true := by
  have he := funext (coordinate_prover_exact cs basis nodes hnodes queryBit (history.length + r) hquery)
  rw [he]
  exact arithmetized_sum_check_complete cs history r tape

/-- Soundness applies to an incorrect initial claim even when the same
candidate supplies arbitrary answers to all coordinate queries. -/
theorem coordinate_checker_sound {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Module (ZMod 2) F] [Fintype I] (cs : List Constraint) (basis : Module.Basis I (ZMod 2) F)
    (nodes : Fin (degreeBound cs + 1) → F) (queryBit : List F → Nat → F → I → Bool)
    (history : List F) (r : Nat) (claim : F)
    (hwrong : claim ≠ SumCheck.partialSum (traceValue cs) history r) :
    (∑ tape : Fin r → F, uniformPrior _ tape *
      ((indicator (SumCheck.passes (traceValue cs)
        (coordinateProver basis nodes queryBit (history.length + r)) (degreeBound cs)
        history tape claim = true) 1 : Nat) : ℝ)) ≤ (r : ℝ) * degreeBound cs / Fintype.card F :=
  arithmetized_sum_check_sound cs history r (coordinateProver basis nodes queryBit (history.length + r)) claim hwrong

end NPOracle.LocalArithmetization
