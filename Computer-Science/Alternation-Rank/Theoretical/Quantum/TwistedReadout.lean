import Theoretical.Quantum.TwistedPhaseGram
import Theoretical.Quantum.OrderedGramSDP
import Paper.RandomizedQuery

open scoped BigOperators ComplexOrder

namespace NPOracle.PhaseGram

variable {a m : Nat}

private abbrev Rank := Fin (a + 1)
private abbrev Gram := Matrix (Rank (a := a)) (Rank (a := a)) ℂ

private noncomputable def matrixTwist (m : Nat) (M : Gram (a := a)) : Gram (a := a) :=
  Matrix.of (twistedConjugate m (fun i j => M i j))

private theorem conjugate_psd {M : Gram (a := a)} (h : M.PosSemidef) :
    (matrixTwist m M).PosSemidef := by
  let v := gramColumns M
  let u (i : Rank (a := a)) := if boundaryTwist m i then -(v (previous a i)) else v (previous a i)
  have he : Matrix.gram ℂ u = matrixTwist m M := by
    ext i j
    rw [← gram_columns M h]
    cases hi : boundaryTwist m i <;> cases hj : boundaryTwist m j <;>
      simp [u, v, matrixTwist, twistedConjugate, sign, hi, hj]
  rw [← he]
  exact Matrix.posSemidef_gram ℂ u

private theorem iterate_conjugate_psd {M : Gram (a := a)} (h : M.PosSemidef) (k : Nat) :
    ((matrixTwist m)^[k] M).PosSemidef := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact conjugate_psd ih

private theorem iterate_conjugate_add (M N : Gram (a := a)) (k : Nat) :
    (matrixTwist m)^[k] (M + N) =
      (matrixTwist m)^[k] M + (matrixTwist m)^[k] N := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    ext i j
    simp [matrixTwist, twistedConjugate, mul_add]

private theorem matrix_twist_iterate (M : Gram (a := a)) (k : Nat) (i j : Rank (a := a)) :
    (matrixTwist m)^[k] M i j = (twistedConjugate m)^[k] (fun i j => M i j) i j := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', matrixTwist, Matrix.of_apply, twistedConjugate, ih]

private theorem iterate_conjugate_diagonal (M : Gram (a := a)) (k : Nat) (i : Rank (a := a)) :
    (matrixTwist m)^[k] M i i = M ((previous a)^[k] i) ((previous a)^[k] i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    change (↑(sign (boundaryTwist m i) * sign (boundaryTwist m i)) : ℂ) *
      (matrixTwist m)^[k] M (previous a i) (previous a i) = _
    rw [ih]
    cases boundaryTwist m i <;> simp [sign]

private theorem parity_previous (hodd : a % 2 = 1) (i : Rank (a := a)) :
    parityLabel (previous a i) = !parityLabel i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [show previous a 0 = Fin.last a from (Equiv.symm_apply_eq _).2 (finRotate_last (n := a)).symm]
    simp [parityLabel, hodd]
  · rw [show previous a j.succ = j.castSucc from (Equiv.symm_apply_eq _).2 (finRotate_of_lt j.isLt).symm]
    have h := parity_label_flips j
    cases h₀ : parityLabel j.castSucc <;> cases h₁ : parityLabel j.succ <;> simp_all

private theorem parity_previous_iterate (hodd : a % 2 = 1) (k : Nat) (i : Rank (a := a)) :
    parityLabel ((previous a)^[k] i) = Bool.xor (parityLabel i) (decide (k % 2 = 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', parity_previous hodd, ih]
    have hn : (decide ((k + 1) % 2 = 1) : Bool) = !(decide (k % 2 = 1)) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [hn]
    cases parityLabel i <;> cases decide (k % 2 = 1) <;> rfl

open Fin.NatCast in
private theorem previous_from_ordinal (k i : Rank (a := a)) :
    (previous a)^[k.val] i = i - k := by
  have h (r : Nat) (i : Rank (a := a)) : (previous a)^[r] i = i - (r : Rank (a := a)) := by
    induction r generalizing i with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply, ih]
      simp only [previous, finRotate_symm_apply, Nat.cast_succ, sub_sub, add_comm]
  simpa only [Fin.cast_val_eq_self] using h k.val i

/-- A POVM's outcome Grams after averaging shifts and flipping the output
label for each odd shift. -/
noncomputable def averagedReadout (m : Nat) (P : Bool → Gram (a := a)) (c : Bool) : Gram (a := a) :=
  (↑((a + 1 : Nat)) : ℂ)⁻¹ • ∑ k : Rank (a := a),
    (matrixTwist m)^[k.val] (P (Bool.xor c (decide (k.val % 2 = 1))))

/-- For an even rank count, averaging translations replaces every correct
diagonal with the original uniform average without losing PSD feasibility. -/
theorem twisted_readout_equalizes (hodd : a % 2 = 1) (P : Bool → Gram (a := a))
    (hP : ∀ b, (P b).PosSemidef) :
    (∀ c, (averagedReadout m P c).PosSemidef) ∧
    averagedReadout m P false + averagedReadout m P true = twistedAverage m (P false + P true) ∧
    ∀ i : Rank (a := a),
      (averagedReadout m P (parityLabel i) i i).re =
        (∑ j : Rank (a := a), (P (parityLabel j) j j).re) / (a + 1 : ℝ) := by
  classical
  constructor
  · intro c
    unfold averagedReadout
    apply Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ fun k _ => iterate_conjugate_psd (hP _) k.val)
    exact inv_nonneg.mpr (by positivity)
  constructor
  · rw [averagedReadout, averagedReadout, ← smul_add, ← Finset.sum_add_distrib]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, twistedAverage]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← matrix_twist_iterate (P false + P true)]
    rw [iterate_conjugate_add]
    cases decide (k.val % 2 = 1) <;> simp [add_comm]
  · intro i
    unfold averagedReadout
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, iterate_conjugate_diagonal]
    simp_rw [← parity_previous_iterate hodd]
    have hsum : (∑ k : Rank (a := a), (P (parityLabel ((previous a)^[k.val] i))
        ((previous a)^[k.val] i) ((previous a)^[k.val] i))) =
        ∑ j : Rank (a := a), P (parityLabel j) j j := by
      simp_rw [previous_from_ordinal]
      let e : Equiv.Perm (Rank (a := a)) :=
        Function.Involutive.toPerm (fun j => i - j) (fun j => show i - (i - j) = j by simp)
      exact Equiv.sum_comp e (fun j => P (parityLabel j) j j)
    rw [hsum]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
      Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_comm]

/-- Simultaneously average the premeasurement Gram and its two outcome Grams. -/
theorem twisted_gram_uniform_readout {G : Gram (a := a)} (hG : PureBatchGram m G)
    (hodd : a % 2 = 1) (P : Bool → Gram (a := a)) (hP : ∀ c, (P c).PosSemidef)
    (hSum : P false + P true = G) :
    PureBatchGram m (twistedAverage m G) ∧
    ∃ Q : Bool → Gram (a := a), (∀ c, (Q c).PosSemidef) ∧
      Q false + Q true = twistedAverage m G ∧
      ∀ i : Rank (a := a), (Q (parityLabel i) i i).re =
        (∑ j : Rank (a := a), (P (parityLabel j) j j).re) / (a + 1 : ℝ) := by
  obtain ⟨hPSD, htotal, hdiag⟩ := twisted_readout_equalizes (m := m) hodd P hP
  rw [hSum] at htotal
  exact ⟨twisted_average_feasible hG, averagedReadout m P, hPSD, htotal, hdiag⟩

open OrderedGramSDP in
/-- A single-batch phase Gram and a PSD outcome decomposition can be compiled
to an actual plan with that decomposition's correct-label lower bound. -/
theorem phase_achieves_of_single_gram {G : Gram (a := a)} (hG : PureBatchGram m G)
    (P : Bool → Gram (a := a)) (hP : ∀ c, (P c).PosSemidef)
    (hSum : P false + P true = G) (p : ℝ) (hp : ∀ i, p ≤ (P (parityLabel i) i i).re) :
    PhaseAchieves a (fun _ => m) 1 p := by
  obtain ⟨weight, hw, hweight, hconvex⟩ := (pure_batch_gram_iff G).mp hG
  let ones : Gram (a := a) := Matrix.of fun _ _ => 1
  have hOnes : ones.PosSemidef := by
    let v := WithLp.toLp 2 fun _ : Unit => (1 : ℂ)
    have hv : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v]
    have he : Matrix.gram ℂ (fun _ : Rank (a := a) => v) = ones := by
      ext i j
      change inner ℂ v v = 1
      simp [inner_self_eq_norm_sq_to_K, hv]
    rw [← he]
    exact Matrix.posSemidef_gram ℂ _
  let grams (t : Fin 2) := if t = 0 then ones else G
  let sectors (w : LegalWord a m) : Gram (a := a) := (weight w) • ones
  have hsplit : (∑ w, sectors w) = ones := by
    ext i j
    simp [sectors, ones, Matrix.sum_apply, ← Complex.ofReal_sum, hweight]
  have hqueried : (∑ w, twistGram w.val (sectors w)) = G := by
    ext i j
    rw [show G i j = convexGram weight i j from congrFun (congrFun hconvex i) j]
    simp only [Matrix.sum_apply, convexGram, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro w _
    cases hi : w.val i <;> cases hj : w.val j <;>
      simp [twistGram, sectors, ones, wordProduct, sign, hi, hj]
  apply phase_achieves_of_feasible
  exact
    { gram := grams
      sector := fun _ => sectors
      measurement := P
      start := fun i j => by simp [grams, ones]
      sector_psd := fun _ w => hOnes.smul (hw w)
      split := fun t => by fin_cases t; exact hsplit
      queried := fun t => by fin_cases t; exact hqueried
      measurement_psd := hP
      measurement_sum := by simpa [Fintype.sum_bool, grams, add_comm] using hSum
      success := hp }

open OrderedGramSDP in
/-- A uniform-prior measurement score is attained at every rank by a
symmetrized one-batch computation. -/
theorem phase_achieves_uniform_readout {G : Gram (a := a)} (hG : PureBatchGram m G)
    (hodd : a % 2 = 1) (P : Bool → Gram (a := a)) (hP : ∀ c, (P c).PosSemidef)
    (hSum : P false + P true = G) :
    PhaseAchieves a (fun _ => m) 1
      ((∑ j : Rank (a := a), (P (parityLabel j) j j).re) / (a + 1 : ℝ)) := by
  obtain ⟨hg, Q, hq, hsum, hdiag⟩ := twisted_gram_uniform_readout hG hodd P hP hSum
  exact phase_achieves_of_single_gram hg Q hq hsum _ (fun i => (hdiag i).ge)

end NPOracle.PhaseGram
