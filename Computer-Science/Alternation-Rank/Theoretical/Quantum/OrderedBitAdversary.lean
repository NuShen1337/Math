import Theoretical.Quantum.OrderedAdversary
import Theoretical.Quantum.QuantumIntervals

open scoped BigOperators

namespace NPOracle

namespace OrderedAdversary

open QuantumQuery

private theorem realInner_isometry {B C : Type} [Fintype B] [Fintype C]
    (f : EuclideanSpace ℂ B → EuclideanSpace ℂ C) (hf : Isometry f) (hzero : f 0 = 0)
    (x y : EuclideanSpace ℂ B) : (inner ℂ (f x) (f y)).re = (inner ℂ x y).re := by
  have hnorm (u : EuclideanSpace ℂ B) : ‖f u‖ = ‖u‖ := by
    simpa only [hzero, dist_zero_right] using hf.dist_eq u 0
  change RCLike.re (inner ℂ (f x) (f y)) = RCLike.re (inner ℂ x y)
  simp only [re_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    ← dist_eq_norm, hf.dist_eq, hnorm]

private theorem basisRelabel_zero {B C : Type} (equiv : B ≃ C) :
    basisRelabel equiv (0 : EuclideanSpace ℂ B) = 0 := by
  ext b
  rfl

private def basisSlice {A R : Type} (x : EuclideanSpace ℂ (A × R)) (u : A) :
    EuclideanSpace ℂ R := WithLp.toLp 2 fun v => x (u, v)

private theorem basisSlice_inner {A R : Type} [Fintype A] [Fintype R]
    (x y : EuclideanSpace ℂ (A × R)) :
    (inner ℂ x y).re = ∑ u, (inner ℂ (basisSlice x u) (basisSlice y u)).re := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Complex.re_sum]
  rfl

private theorem basisSlice_norm_sq {A R : Type} [Fintype A] [Fintype R]
    (x : EuclideanSpace ℂ (A × R)) : (∑ u, ‖basisSlice x u‖ ^ 2) = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

private def responseFlip {k : Nat} {Work : Type} (word : Fin k → Bool) (b : (Fin k → Bool) × Work) :
    (Fin k → Bool) × Work := (fun i => Bool.xor (b.1 i) (word i), b.2)

private theorem responseFlip_involutive {k : Nat} {Work : Type} (word : Fin k → Bool) :
    Function.Involutive (responseFlip (Work := Work) word) := by
  intro b
  refine Prod.ext ?_ rfl
  funext i
  change Bool.xor (Bool.xor (b.1 i) (word i)) (word i) = b.1 i
  cases b.1 i <;> cases word i <;> rfl

private def responsePermutation {k : Nat} {Work : Type} (word : Fin k → Bool) :
    Equiv.Perm ((Fin k → Bool) × Work) := (responseFlip_involutive word).toPerm (responseFlip word)

private theorem basisSlice_batch {k : Nat} {Addr Work : Type}
    (f : Addr → Bool) (x : EuclideanSpace ℂ (BatchBasis Addr Work k)) (u : Fin k → Addr) :
    basisSlice (basisPermutation (batchPermutation f) x) u =
      basisPermutation (responsePermutation (f ∘ u)) (basisSlice x u) := by
  ext v
  rfl

private theorem response_inner_change {k : Nat} {Work : Type} [Fintype ((Fin k → Bool) × Work)]
    (s t : Fin k → Bool) (x y : EuclideanSpace ℂ ((Fin k → Bool) × Work)) :
    (inner ℂ x y).re - (inner ℂ (basisPermutation (responsePermutation s) x)
      (basisPermutation (responsePermutation t) y)).re ≤
        if s ≠ t then 2 * (‖x‖ * ‖y‖) else 0 := by
  by_cases h : s = t
  · subst t
    rw [realInner_isometry _ (basisRelabel_isometry _) (basisRelabel_zero _)]
    simp
  · rw [ite_eq_left h]
    let u := basisPermutation (responsePermutation s) x
    let v := basisPermutation (responsePermutation t) y
    have hbefore := (Complex.re_le_norm (inner ℂ x y)).trans (norm_inner_le_norm x y)
    have hafter : (-inner ℂ u v).re ≤ ‖u‖ * ‖v‖ :=
      (Complex.re_le_norm _).trans (by simpa only [norm_neg] using (norm_inner_le_norm (𝕜 := ℂ) u v))
    change (inner ℂ x y).re - (inner ℂ u v).re ≤ _
    simp only [Complex.neg_re, show ‖u‖ = ‖x‖ from basisRelabel_norm _ _,
      show ‖v‖ = ‖y‖ from basisRelabel_norm _ _] at hafter
    linarith only [hbefore, hafter]

private theorem threshold_agrees {a : Nat} (i j : Fin (a + 1)) (cut : Fin (a + 2))
    (h : ¬ (min i.val j.val < cut.val ∧ cut.val ≤ max i.val j.val)) :
    thresholdAnswer i cut = thresholdAnswer j cut := by
  unfold thresholdAnswer
  apply decide_eq_decide.mpr
  omega

/-- Group query basis states by their addresses. Inside an address slice,
the bit oracle only permutes the response bits and preserves its norm. -/
theorem bit_batch_progress {a : Nat} {width : Nat → Nat} {B : Type} [Fintype B]
    (P : Plan (Fin (a + 2)) B width) (t : Nat) :
    progressOf (fun i => P.state t (thresholdAnswer i)) -
      progressOf (fun i => P.state (t + 1) (thresholdAnswer i)) ≤
        2 * (Real.pi + 1) * Nat.clog 2 (width t + 1) := by
  classical
  have hn : Nonempty B := by
    by_contra! hempty
    have hzero : ‖P.initial‖ ^ 2 = 0 := by simp [EuclideanSpace.norm_sq_eq]
    rw [P.initial_unit] at hzero
    norm_num at hzero
  obtain ⟨b₀⟩ := hn
  let batch := P.batch t
  let A := Fin (width t) → batch.Label
  let R := (Fin (width t) → Bool) × batch.Work
  let _ : Fintype A := by
    let embed (u : A) : B := batch.layout.symm (u, (batch.layout b₀).2)
    let _ : Finite A := Finite.of_injective embed fun u v h => by
      simpa only [embed, Equiv.apply_symm_apply] using congrArg (fun b => (batch.layout b).1) h
    exact Fintype.ofFinite A
  let _ : Fintype R := by
    let embed (v : R) : B := batch.layout.symm ((batch.layout b₀).1, v)
    let _ : Finite R := Finite.of_injective embed fun u v h => by
      simpa only [embed, Equiv.apply_symm_apply] using congrArg (fun b => (batch.layout b).2) h
    exact Fintype.ofFinite R
  let _ : Fintype (BatchBasis batch.Label batch.Work (width t)) :=
    inferInstanceAs (Fintype (A × R))
  let before (i : Fin (a + 1)) := P.state t (thresholdAnswer i)
  let after (i : Fin (a + 1)) := P.state (t + 1) (thresholdAnswer i)
  let laidOut (i : Fin (a + 1)) := basisRelabel batch.layout (before i)
  let cuts (u : A) := List.ofFn fun p => (batch.key (u p)).val
  let word (u : A) (i : Fin (a + 1)) (p : Fin (width t)) := thresholdAnswer i (batch.key (u p))
  apply progress_step before after (width t) cuts word (fun u i => ‖basisSlice (laidOut i) u‖)
  · intro u
    simp [cuts]
  · intro u i j h
    funext p
    apply threshold_agrees
    intro hcut
    exact h ⟨_, List.mem_ofFn.mpr ⟨p, rfl⟩, hcut⟩
  · intro i
    rw [basisSlice_norm_sq, basisRelabel_norm, state_norm, one_pow]
  · intro i j
    have hpre : (inner ℂ (laidOut i) (laidOut j)).re = (inner ℂ (before i) (before j)).re :=
      realInner_isometry _ (basisRelabel_isometry _) (basisRelabel_zero _) _ _
    let queried (i : Fin (a + 1)) :=
      basisPermutation (batchPermutation (thresholdAnswer i ∘ batch.key)) (laidOut i)
    have hafter (i : Fin (a + 1)) : after i = P.post t (basisRelabel batch.layout.symm (queried i)) := rfl
    have hundo : (inner ℂ (basisRelabel batch.layout.symm (queried i))
        (basisRelabel batch.layout.symm (queried j))).re = (inner ℂ (queried i) (queried j)).re :=
      realInner_isometry _ (basisRelabel_isometry _) (basisRelabel_zero _) _ _
    rw [hafter i, hafter j, realInner_isometry (P.post t) (P.post_isometry t) (P.post_zero t),
      hundo, ← hpre, basisSlice_inner, basisSlice_inner, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    dsimp only [queried]
    rw [basisSlice_batch, basisSlice_batch]
    change (inner ℂ (basisSlice (laidOut i) u) (basisSlice (laidOut j) u)).re -
      (inner ℂ (basisPermutation (responsePermutation (word u i)) (basisSlice (laidOut i) u))
        (basisPermutation (responsePermutation (word u j)) (basisSlice (laidOut j) u))).re ≤ _
    have h := response_inner_change (word u i) (word u j) (basisSlice (laidOut i) u)
      (basisSlice (laidOut j) u)
    by_cases he : word u i = word u j
    · simpa only [he, ne_eq, not_true_eq_false, ite_false, mul_zero] using h
    · simp only [ite_eq_left he] at h ⊢
      exact h

section Mixture

variable {Ω : Type} [Fintype Ω] {B : Ω → Type} [∀ z, Fintype (B z)]

private noncomputable def weightedState (prior : Ω → ℝ) (x : ∀ z, EuclideanSpace ℂ (B z)) :
    EuclideanSpace ℂ (Σ z, B z) :=
  WithLp.toLp 2 fun zb => (Real.sqrt (prior zb.1) : ℂ) * x zb.1 zb.2

omit [Fintype Ω] [∀ z, Fintype (B z)] in
private theorem weightedSlice (prior : Ω → ℝ) (x : ∀ z, EuclideanSpace ℂ (B z)) (z : Ω) :
    (WithLp.toLp 2 fun b : B z => weightedState prior x ⟨z, b⟩) =
      (Real.sqrt (prior z) : ℂ) • x z := rfl

private theorem weightedInner (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (x y : ∀ z, EuclideanSpace ℂ (B z)) :
    (inner ℂ (weightedState prior x) (weightedState prior y)).re =
      ∑ z, prior z * (inner ℂ (x z) (y z)).re := by
  have hs : (inner ℂ (weightedState prior x) (weightedState prior y)).re =
      ∑ z, (inner ℂ (WithLp.toLp 2 fun b : B z => weightedState prior x ⟨z, b⟩)
        (WithLp.toLp 2 fun b : B z => weightedState prior y ⟨z, b⟩)).re := by
    simp only [PiLp.inner_apply, Fintype.sum_sigma, Complex.re_sum]
  rw [hs]
  apply Finset.sum_congr rfl
  intro z _
  rw [weightedSlice, weightedSlice, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    ← pow_two, Real.sq_sqrt (hp z)]
  simp [Complex.mul_re]

omit [Fintype Ω] [∀ z, Fintype (B z)] in
private theorem weightedMass (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (x : ∀ z, EuclideanSpace ℂ (B z)) (z : Ω) (b : B z) :
    ‖weightedState prior x ⟨z, b⟩‖ ^ 2 = prior z * ‖x z b‖ ^ 2 := by
  change ‖(Real.sqrt (prior z) : ℂ) * x z b‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp z)]

private theorem weightedUnit (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z) (hprior : ∑ z, prior z = 1)
    (x : ∀ z, EuclideanSpace ℂ (B z)) (hunit : ∀ z, ‖x z‖ = 1) :
    ‖weightedState prior x‖ = 1 := by
  have he : ‖weightedState prior x‖ ^ 2 = 1 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, weightedMass prior hp,
      ← Finset.mul_sum]
    simp_rw [← EuclideanSpace.norm_sq_eq, hunit, one_pow, mul_one, hprior]
  nlinarith [norm_nonneg (weightedState prior x)]

private theorem weightedEvent (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (x : ∀ z, EuclideanSpace ℂ (B z)) (event : ∀ z, B z → Prop) :
    eventProbability (fun zb => event zb.1 zb.2) (weightedState prior x) =
      ∑ z, prior z * eventProbability (event z) (x z) := by
  simp only [eventProbability, Fintype.sum_sigma, weightedMass prior hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro b _
  by_cases he : event z b <;> simp [he]

private theorem weightedProgress {a : Nat} (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (x : ∀ z, Fin (a + 1) → EuclideanSpace ℂ (B z)) :
    progressOf (fun i => weightedState prior (fun z => x z i)) =
      ∑ z, prior z * progressOf (x z) := by
  unfold progressOf
  simp only [weightedInner prior hp, Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  let f (z : Ω) (i j : Fin (a + 1)) := prior z * (kernel i.val j.val * (inner ℂ (x z i) (x z j)).re)
  calc
    _ = ∑ i : Fin (a + 1), ∑ j : Fin (a + 1), ∑ z, f z i j := by
      simp only [f, mul_left_comm]
    _ = ∑ i : Fin (a + 1), ∑ z, ∑ j : Fin (a + 1), f z i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ i : Fin (a + 1), ∑ j : Fin (a + 1), f z i j := Finset.sum_comm
    _ = _ := rfl

/-- A finite mixture can use a different width, workspace and number of
batches in each branch. Its weighted query cost obeys the UQ7 bound. -/
theorem bit_mixture_variable_schedule_lower {a : Nat} (r : Ω → Nat) (width : Ω → Nat → Nat)
    (P : ∀ z, Plan (Fin (a + 2)) (B z) (width z)) (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (hprior : ∑ z, prior z = 1) (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hs : ∀ i, 1 - ε ≤ ∑ z, prior z *
      eventProbability (fun b => (P z).output b = parityLabel i) ((P z).state (r z) (thresholdAnswer i))) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (2 * (Real.pi + 1)) ≤
      ∑ z, prior z * ∑ t ∈ Finset.range (r z), (Nat.clog 2 (width z t + 1) : ℝ) := by
  let states (z : Ω) (t : Nat) (i : Fin (a + 1)) := (P z).state t (thresholdAnswer i)
  let final (i : Fin (a + 1)) := weightedState prior fun z => states z (r z) i
  have hunit (i : Fin (a + 1)) : ‖final i‖ = 1 :=
    weightedUnit prior hp hprior _ fun z => state_norm (P z) (r z) (thresholdAnswer i)
  have hfinal : progressOf final ≤ (2 * Real.sqrt (ε * (1 - ε))) * initialWeight a := by
    apply progress_final_le
    apply parity_success_overlap final hunit ε hε hhalf (fun zb => (P zb.1).output zb.2)
    intro i
    change 1 - ε ≤ eventProbability (fun zb => (P zb.1).output zb.2 = parityLabel i)
      (weightedState prior (fun z => states z (r z) i))
    rw [weightedEvent prior hp _ (fun z b => (P z).output b = parityLabel i)]
    exact hs i
  have hcost (z : Ω) (s : Nat) : initialWeight a - progressOf (states z s) ≤
      2 * (Real.pi + 1) * ∑ t ∈ Finset.range s, (Nat.clog 2 (width z t + 1) : ℝ) := by
    induction s with
    | zero =>
      have hi : progressOf (states z 0) = initialWeight a :=
        progress_initial (P z).initial (P z).initial_unit
      simp [hi]
    | succ s ih =>
      rw [Finset.sum_range_succ, mul_add]
      have step : progressOf (states z s) - progressOf (states z (s + 1)) ≤
          2 * (Real.pi + 1) * Nat.clog 2 (width z s + 1) := bit_batch_progress (P z) s
      linarith only [ih, step]
  have havg := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (hcost z (r z)) (hp z)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul _ _ (initialWeight a),
    hprior, one_mul] at havg
  have rhs (z : Ω) : prior z *
      (2 * (Real.pi + 1) * ∑ t ∈ Finset.range (r z), (Nat.clog 2 (width z t + 1) : ℝ)) =
      2 * (Real.pi + 1) * (prior z * ∑ t ∈ Finset.range (r z), (Nat.clog 2 (width z t + 1) : ℝ)) := by ring
  simp only [rhs, ← Finset.mul_sum] at havg
  rw [weightedProgress prior hp (fun z => states z (r z))] at hfinal
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [havg, hfinal]

end Mixture

/-- The constant-schedule special case of the variable-schedule mixture bound. -/
theorem bit_mixture_adversary_lower {Ω B : Type} [Fintype Ω] [Fintype B]
    {a r : Nat} {width : Nat → Nat}
    (P : Ω → Plan (Fin (a + 2)) B width) (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (hprior : ∑ z, prior z = 1) (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hs : ∀ i, 1 - ε ≤ ∑ z, prior z *
      eventProbability (fun b => (P z).output b = parityLabel i) ((P z).state r (thresholdAnswer i))) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (2 * (Real.pi + 1)) ≤
      ∑ t ∈ Finset.range r, (Nat.clog 2 (width t + 1) : ℝ) := by
  simpa only [← Finset.sum_mul, hprior, one_mul] using
    bit_mixture_variable_schedule_lower (B := fun _ => B) (fun _ => r) (fun _ => width) P
      prior hp hprior ε hε hhalf hs

end OrderedAdversary

end NPOracle
