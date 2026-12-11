import Theoretical.Probability.FiniteProbability
import Theoretical.Recovery.FixedKeyExtraction
import MathlibImports

namespace NuSeal
open FiniteRealLaw
open scoped BigOperators

/-- The deterministic selector argument becomes a probability statement only
after fixing the complete context and supplying its simultaneous estimation
event. The concentration bound is an explicit separate obligation. -/
theorem fixed_key_success_from_estimation
    {Ω : Type*} [Fintype Ω] {length : Nat}
    (μ : FiniteRealLaw Ω) (verify : (Fin length → Bool) → Bool)
    (selector : Fin length → Bool)
    (zero one zeta beta error nu : ℝ) (probe : Fin length → ℝ)
    (zeroHat oneHat : Ω → ℝ) (probeHat : Ω → Fin length → ℝ)
    (estimationGood : Ω → Prop)
    (hz : 0 < zeta) (hgap : zeta ≤ one - zero)
    (hbeta : beta ≤ zeta / 16) (herror : error ≤ zeta / 8)
    (hinvalid : verify selector ≠ true → |one - zero| ≤ 2 * beta)
    (hclose : ∀ j, verify selector = true →
      |probe j - (if selector j then one else zero)| ≤ 2 * beta)
    (hzero : ∀ ω, estimationGood ω → |zeroHat ω - zero| ≤ error)
    (hone : ∀ ω, estimationGood ω → |oneHat ω - one| ≤ error)
    (hprobe : ∀ ω, estimationGood ω → ∀ j, |probeHat ω j - probe j| ≤ error)
    (hfailure : μ.prob (fun ω => ¬ estimationGood ω) ≤ nu) :
    1 - nu ≤ μ.prob (fun ω =>
      verify (fun j => nearestBaseline (zeroHat ω) (oneHat ω) (probeHat ω j)) = true) := by
  have hmono : μ.prob estimationGood ≤ μ.prob (fun ω =>
      verify (fun j => nearestBaseline (zeroHat ω) (oneHat ω) (probeHat ω j)) = true) := by
    apply μ.prob_mono
    intro ω hω
    exact (fixed_key_specification_extraction verify selector zero one (zeroHat ω)
      (oneHat ω) zeta beta error probe (probeHat ω) hz hgap hbeta herror
      hinvalid hclose (hzero ω hω) (hone ω hω) (hprobe ω hω)).2
  rw [μ.prob_compl] at hfailure
  linarith

/-- The exact positive-part loss of the original iO route. This quantity does
not introduce a per-probe multiple of the fixed-mean endpoint error. -/
noncomputable def sourceSuccessRate (epsilon nuE deltaSim deltaSource : ℝ) : ℝ :=
  max 0 (epsilon * (1 - nuE) - deltaSim - deltaSource)

/-- Conditional finite attack-to-source composition. `test` is the Boolean interface for the intended public
test; implementation and resource certification are separate. Only its
acceptance probability is migrated, never the semantic event
`good`. `H` is drawn once in the joint context; `run` is the whole subsequent
extraction experiment. Each isolation slice uses the same simulation law.

The cryptographic comparison bounds and every-answer reconstruction condition
remain explicit obligations. This theorem does not pretend to construct iO, OT,
garbling, or the compiler from probability algebra. -/
theorem finite_original_trial_bound
    {Pub Desc Out Slice Witness : Type*}
    [Fintype Pub] [Fintype Desc] [Fintype Out] [Fintype Slice]
    (keyLaw : FiniteRealLaw Pub) (H : Pub → FiniteRealLaw Desc)
    (run : Pub × Desc → FiniteRealLaw Out)
    (good : Pub × Desc → Prop) (test : Out → Bool)
    (sim : FiniteRealLaw Out) (sliceLaw : FiniteRealLaw Slice)
    (isolated : Slice → Prop) (source : Slice → FiniteRealLaw Out)
    (decode : Slice → Out → Witness) (verify : Witness → Bool)
    (nuE deltaSim deltaSource : ℝ)
    (hgood : ∀ context, good context →
      1 - nuE ≤ (run context).prob (fun out => test out = true))
    (hsim : |((freshContext keyLaw H).joint run).prob
      (fun contextOut => test contextOut.2 = true) - sim.prob (fun out => test out = true)|
      ≤ deltaSim)
    (hsource : ∀ s, isolated s →
      |sim.prob (fun out => test out = true) -
        (source s).prob (fun out => test out = true)| ≤ deltaSource)
    (hreconstruct : ∀ s, isolated s → ∀ out, 0 < (source s).weight out →
      test out = true → verify (decode s out) = true) :
    sliceLaw.prob isolated * sourceSuccessRate
      ((freshContext keyLaw H).prob good) nuE deltaSim deltaSource ≤
        (sliceLaw.joint source).prob
          (fun sliceOut => verify (decode sliceOut.1 sliceOut.2) = true) := by
  have hreal := fresh_good_success keyLaw H run good
    (fun contextOut => test contextOut.2 = true) nuE hgood
  have hslice : ∀ s, isolated s →
      sourceSuccessRate ((freshContext keyLaw H).prob good) nuE deltaSim deltaSource ≤
        (source s).prob (fun out => verify (decode s out) = true) := by
    intro s hs
    have hmono : (source s).prob (fun out => test out = true) ≤
        (source s).prob (fun out => verify (decode s out) = true) := by
      exact (source s).prob_mono_on_support (hreconstruct s hs)
    have h := hybrid_loss_positive_part
      ((freshContext keyLaw H).prob good) nuE deltaSim deltaSource 0
      (((freshContext keyLaw H).joint run).prob (fun contextOut => test contextOut.2 = true))
      (sim.prob (fun out => test out = true))
      ((source s).prob (fun out => test out = true))
      ((source s).prob (fun out => verify (decode s out) = true))
      hreal hsim (hsource s hs) (by simpa using hmono) ((source s).prob_nonneg _)
    simpa [sourceSuccessRate] using h
  rw [prob_joint]
  exact sliceLaw.good_event_expectation_lower_bound isolated _ _
    (fun s => (source s).prob_nonneg _) hslice

theorem source_success_rate_threshold (epsilon epsilon0 nuE deltaSim deltaSource : ℝ)
    (hepsilon : epsilon0 ≤ epsilon) (hepsilon0 : 0 ≤ epsilon0)
    (hnu : nuE ≤ 1 / 4) (hloss : deltaSim + deltaSource ≤ epsilon0 / 4) :
    epsilon0 / 2 ≤ sourceSuccessRate epsilon nuE deltaSim deltaSource := by
  have hn : 0 ≤ 1 - nuE := by linarith
  have hm := mul_le_mul_of_nonneg_right hepsilon hn
  have hm0 : epsilon0 * (3 / 4) ≤ epsilon0 * (1 - nuE) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hepsilon0
  have hmax := le_max_right 0 (epsilon * (1 - nuE) - deltaSim - deltaSource)
  unfold sourceSuccessRate
  linarith

/-- Isolation is paid once by averaging uniform conditional bounds; it need not
be independent of the source experiment. -/
theorem isolation_trial_threshold (isolationMass trial epsilon0 rate L : ℝ)
    (hL : 0 < L) (hepsilon : 0 ≤ epsilon0)
    (hiso : 3 / (16 * L) ≤ isolationMass)
    (hrate : epsilon0 / 2 ≤ rate)
    (htrial : isolationMass * rate ≤ trial) :
    3 * epsilon0 / (32 * L) ≤ trial := by
  have hi0 : 0 ≤ 3 / (16 * L) := by positivity
  have hr0 : 0 ≤ rate := by linarith
  have hmul := mul_le_mul hiso hrate (by linarith) (by linarith)
  have hid : 3 / (16 * L) * (epsilon0 / 2) = 3 * epsilon0 / (32 * L) := by ring
  rw [hid] at hmul
  exact le_trans hmul htrial

/-- The exponential tail constant is proved, rather than numerically assumed. -/
theorem exp_negative_three_halves_lt_third : Real.exp (-(3 / 2 : ℝ)) < 1 / 3 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 3
  have hthree : (3 : ℝ) < Real.exp (3 / 2) := by
    norm_num [Finset.sum_range_succ] at hsum
    linarith
  rw [Real.exp_neg]
  simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 3) hthree)

/-- Real-valued Bernoulli tail arithmetic, applicable to a proven product law
of independent complete trials. It asserts no independence on its own. -/
theorem independent_trial_tail_bound (p : ℝ) (R : Nat)
    (_hp : 0 ≤ p) (hp1 : p ≤ 1) (hcost : 3 / 2 ≤ (R : ℝ) * p) :
    (1 - p) ^ R < 1 / 3 := by
  have hpow : (1 - p) ^ R ≤ (Real.exp (-p)) ^ R := by
    exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) R
  have hexp : (Real.exp (-p)) ^ R = Real.exp (-((R : ℝ) * p)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hpow
  have hle : Real.exp (-((R : ℝ) * p)) ≤ Real.exp (-(3 / 2 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith
  exact lt_of_le_of_lt (le_trans hpow hle) exp_negative_three_halves_lt_third

/-- The prescribed integer trial budget has the required exponent. -/
theorem prescribed_trial_budget (p epsilon0 L : ℝ) (R : Nat)
    (heps : 0 < epsilon0) (hL : 0 < L)
    (hp : 3 * epsilon0 / (32 * L) ≤ p)
    (hR : 16 * L / epsilon0 ≤ (R : ℝ)) : 3 / 2 ≤ (R : ℝ) * p := by
  have hp0 : 0 ≤ p := le_trans (by positivity) hp
  have hmul := mul_le_mul hR hp (by positivity) (by positivity)
  have hid : (16 * L / epsilon0) * (3 * epsilon0 / (32 * L)) = (3 / 2 : ℝ) := by
    field_simp
    ring
  rw [hid] at hmul
  exact hmul

/-- The finite conditional main composition. Repetition is constructed from
independent copies of the complete trial law `(sliceLaw.joint source)`.
This proves the quantitative finite kernel, not the uninstantiated primitive,
compiler, quantum-semantics, or resource interfaces listed as hypotheses. -/
theorem finite_conditional_reduction
    {Pub Desc Out Slice Witness : Type*}
    [Fintype Pub] [Fintype Desc] [Fintype Out] [Fintype Slice]
    (keyLaw : FiniteRealLaw Pub) (H : Pub → FiniteRealLaw Desc)
    (run : Pub × Desc → FiniteRealLaw Out)
    (good : Pub × Desc → Prop) (test : Out → Bool)
    (sim : FiniteRealLaw Out) (sliceLaw : FiniteRealLaw Slice)
    (isolated : Slice → Prop) (source : Slice → FiniteRealLaw Out)
    (decode : Slice → Out → Witness) (verify : Witness → Bool)
    (nuE deltaSim deltaSource epsilon0 L : ℝ) (R : Nat)
    (hgood : ∀ context, good context →
      1 - nuE ≤ (run context).prob (fun out => test out = true))
    (hsim : |((freshContext keyLaw H).joint run).prob
      (fun contextOut => test contextOut.2 = true) - sim.prob (fun out => test out = true)|
      ≤ deltaSim)
    (hsource : ∀ s, isolated s →
      |sim.prob (fun out => test out = true) -
        (source s).prob (fun out => test out = true)| ≤ deltaSource)
    (hreconstruct : ∀ s, isolated s → ∀ out, 0 < (source s).weight out →
      test out = true → verify (decode s out) = true)
    (heps : 0 < epsilon0) (hmass : epsilon0 ≤ (freshContext keyLaw H).prob good)
    (hnu : nuE ≤ 1 / 4) (hloss : deltaSim + deltaSource ≤ epsilon0 / 4)
    (hL : 0 < L) (hiso : 3 / (16 * L) ≤ sliceLaw.prob isolated)
    (hR : 16 * L / epsilon0 ≤ (R : ℝ)) :
    2 / 3 < ((sliceLaw.joint source).iid R).prob (fun trials =>
      ∃ i, verify (decode (trials i).1 (trials i).2) = true) := by
  let trial := sliceLaw.joint source
  let success := fun sliceOut : Slice × Out =>
    verify (decode sliceOut.1 sliceOut.2) = true
  have htrial := finite_original_trial_bound keyLaw H run good test sim sliceLaw
    isolated source decode verify nuE deltaSim deltaSource hgood hsim hsource hreconstruct
  have hrate := source_success_rate_threshold _ epsilon0 nuE deltaSim deltaSource
    hmass (le_of_lt heps) hnu hloss
  have hp : 3 * epsilon0 / (32 * L) ≤ trial.prob success :=
    isolation_trial_threshold _ _ epsilon0 _ L hL (le_of_lt heps) hiso hrate htrial
  have hcost := prescribed_trial_budget (trial.prob success) epsilon0 L R heps hL hp hR
  have htail := independent_trial_tail_bound (trial.prob success) R
    (trial.prob_nonneg success) (trial.prob_le_one success) hcost
  have hid := trial.iid_any_success R success
  change 2 / 3 < (trial.iid R).prob (fun trials => ∃ i, success (trials i))
  rw [hid]
  linarith

end NuSeal
