import Theoretical.Quantum.OrderedPhase

open scoped BigOperators

namespace NPOracle

private noncomputable def rootTwo : ℂ := ↑(Real.sqrt 2)

private theorem rootTwo_sq : rootTwo ^ 2 = 2 := by
  rw [rootTwo, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem norm_rootTwo_sq : ‖rootTwo‖ ^ 2 = 2 := by
  rw [rootTwo, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
    Real.sq_sqrt (by norm_num)]

noncomputable def pairHadamard (x : EuclideanSpace ℂ Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b => (if b then x false - x true else x false + x true) / rootTwo

private theorem hadamard_apply (x : EuclideanSpace ℂ Bool) (b : Bool) :
    pairHadamard x b = (if b then x false - x true else x false + x true) / rootTwo := rfl

theorem pairHadamard_norm (x : EuclideanSpace ℂ Bool) : ‖pairHadamard x‖ = ‖x‖ := by
  have he : ‖pairHadamard x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, hadamard_apply, ite_true,
      Bool.false_eq_true, ite_false, norm_div, div_pow, norm_rootTwo_sq]
    rw [← add_div, add_comm (‖x false - x true‖ ^ 2),
      parallelogram_law_with_norm ℂ (x false) (x true)]
    ring
  exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _))
    (le_of_sq_le_sq he.ge (norm_nonneg _))

theorem pairHadamard_isometry : Isometry pairHadamard := by
  apply Isometry.of_dist_eq
  intro x y
  have he : pairHadamard x - pairHadamard y = pairHadamard (x - y) := by
    ext b
    change pairHadamard x b - pairHadamard y b = pairHadamard (x - y) b
    cases b <;> simp [hadamard_apply] <;> ring
  rw [dist_eq_norm, dist_eq_norm, he, pairHadamard_norm]

private def firstBasis : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b => if b then 0 else 1

theorem first_basis_norm : ‖firstBasis‖ = 1 := by
  have he : ‖firstBasis‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    norm_num [firstBasis]
  exact le_antisymm (le_of_sq_le_sq (by simpa using he.le) (by norm_num))
    (le_of_sq_le_sq (by simpa using he.ge) (norm_nonneg _))

private theorem prepared_coordinate (b : Bool) : pairHadamard firstBasis b = 1 / rootTwo := by
  cases b <;> simp [hadamard_apply, firstBasis]

private theorem twice_prepared : (1 / rootTwo + 1 / rootTwo) / rootTwo = 1 := by
  rw [← add_div, div_div, ← pow_two, rootTwo_sq]
  norm_num

/-- One phase query between two Hadamard operations gives the XOR of the two
queried bits with probability one. -/
theorem deutsch_pair_probability (s : Bool → Bool) :
    eventProbability (fun b : Bool => b = true)
      (pairHadamard (phaseState s (pairHadamard firstBasis))) =
      if Bool.xor (s false) (s true) then 1 else 0 := by
  have hneg : (-(1 / rootTwo) - (1 / rootTwo)) / rootTwo = -1 := by
    rw [sub_eq_add_neg, ← neg_add, neg_div, twice_prepared]
  simp only [eventProbability, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_zero]
  rw [hadamard_apply]
  change ‖((if s false then -(pairHadamard firstBasis false) else pairHadamard firstBasis false) -
      (if s true then -(pairHadamard firstBasis true) else pairHadamard firstBasis true)) / rootTwo‖ ^ 2 = _
  rw [prepared_coordinate, prepared_coordinate]
  cases s false <;> cases s true <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · simp
  · rw [show (1 / rootTwo - -(1 / rootTwo)) / rootTwo =
      (1 / rootTwo + 1 / rootTwo) / rootTwo by ring, twice_prepared]
    simp
  · rw [hneg]
    simp
  · simp

theorem deutsch_pair_exact :
    ∃ init : EuclideanSpace ℂ Bool, ∃ post : EuclideanSpace ℂ Bool → EuclideanSpace ℂ Bool,
      ‖init‖ = 1 ∧ Isometry post ∧ ∀ s : Bool → Bool,
        eventProbability (fun b : Bool => b = true) (post (phaseState s init)) =
          if Bool.xor (s false) (s true) then 1 else 0 :=
  ⟨pairHadamard firstBasis, pairHadamard, (pairHadamard_norm _).trans first_basis_norm,
    pairHadamard_isometry, deutsch_pair_probability⟩

end NPOracle
