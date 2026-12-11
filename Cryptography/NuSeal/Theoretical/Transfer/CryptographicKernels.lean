import Theoretical.Probability.OrientedSampler

namespace NuSeal
open scoped BigOperators

namespace FiniteRealLaw

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- A deterministic output, embedded in the full finite-law interface. -/
noncomputable def pure (a : A) : FiniteRealLaw A := by
  classical
  exact ⟨fun x => if x = a then 1 else 0, by intro x; split <;> norm_num, by simp⟩

/-- Run a finite output kernel after sampling its input. Real weights also
cover finite classical outputs of a randomized or quantum program. -/
noncomputable def bind (μ : FiniteRealLaw A) (K : A → FiniteRealLaw B) :
    FiniteRealLaw B := (μ.joint K).map Prod.snd

@[simp] theorem expect_pure (a : A) (f : A → ℝ) :
    (pure a).expect f = f a := by
  classical
  simp [pure, expect]

/-- Tower identity for a full output kernel; no deterministic-test restriction. -/
theorem expect_bind (μ : FiniteRealLaw A) (K : A → FiniteRealLaw B) (f : B → ℝ) :
    (μ.bind K).expect f = μ.expect (fun a => (K a).expect f) := by
  simp only [bind, expect_map, expect_joint]

/-- Independent finite samples can be drawn in either order. -/
theorem expect_comm (μ : FiniteRealLaw A) (ν : FiniteRealLaw B) (f : A → B → ℝ) :
    μ.expect (fun a => ν.expect (f a)) = ν.expect (fun b => μ.expect (fun a => f a b)) := by
  simp only [expect, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Laws agree when every real expectation agrees. This is mathematical
extensionality, not permission to use unbounded tests in a security premise. -/
theorem eq_of_expect_eq (μ ν : FiniteRealLaw A)
    (h : ∀ f : A → ℝ, μ.expect f = ν.expect f) : μ = ν := by
  classical
  have hw : μ.weight = ν.weight := by
    funext a
    simpa [expect] using h (fun x => if x = a then 1 else 0)
  cases μ
  cases ν
  simp_all

theorem bind_pure (μ : FiniteRealLaw A) : μ.bind pure = μ := by
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind, expect_pure]

theorem pure_bind (a : A) (K : A → FiniteRealLaw B) : (pure a).bind K = K a := by
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind, expect_pure]

theorem bind_assoc (μ : FiniteRealLaw A) (K : A → FiniteRealLaw B)
    (L : B → FiniteRealLaw C) :
    (μ.bind K).bind L = μ.bind (fun a => (K a).bind L) := by
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind]

theorem bind_const (μ : FiniteRealLaw A) (ν : FiniteRealLaw B) :
    μ.bind (fun _ => ν) = ν := by
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind, expect_const]

theorem bind_map (μ : FiniteRealLaw A) (g : A → B) (K : B → FiniteRealLaw C) :
    (μ.map g).bind K = μ.bind (fun a => K (g a)) := by
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind, expect_map]

theorem bind_comm (μ : FiniteRealLaw A) (ν : FiniteRealLaw B)
    (K : A → B → FiniteRealLaw C) :
    μ.bind (fun a => ν.bind (K a)) = ν.bind (fun b => μ.bind (fun a => K a b)) := by
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind]
  exact expect_comm μ ν (fun a b => (K a b).expect f)

/-- Weight extensionality for normalized finite laws. -/
theorem eq_of_weight_eq (μ ν : FiniteRealLaw A) (h : μ.weight = ν.weight) : μ = ν := by
  cases μ
  cases ν
  simp_all

theorem prob_singleton_weight (μ : FiniteRealLaw A) (a : A) :
    μ.prob (fun x => x = a) = μ.weight a := by
  classical
  simp [prob, expect, indicator]

theorem map_weight_prob (μ : FiniteRealLaw A) (f : A → B) (b : B) :
    (μ.map f).weight b = μ.prob (fun a => f a = b) := by
  rw [← prob_singleton_weight, prob_map]

/-- Coordinatewise pushforward preserves the explicit independent product.
This is an exact law identity, valid for nonidentical coordinate laws. -/
theorem independent_map {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → FiniteRealLaw A) (f : I → A → B) :
    (independent K).map (fun xs i => f i (xs i)) =
      independent (fun i => (K i).map (f i)) := by
  classical
  apply eq_of_weight_eq
  funext ys
  rw [map_weight_prob]
  have heq : (fun xs : I → A => (fun i => f i (xs i)) = ys) =
      (fun xs => ∀ i, f i (xs i) = ys i) := by
    funext xs
    exact propext funext_iff
  rw [heq, prob_independent_all K (fun i a => f i a = ys i)]
  simp only [independent, map_weight_prob]

/-- A uniform Cartesian pair is exactly two independent uniform samples. -/
theorem uniform_prod [Nonempty A] [Nonempty B] :
    uniform (A × B) = (uniform A).joint (fun _ => uniform B) := by
  apply eq_of_weight_eq
  funext ab
  simp [uniform, joint, Fintype.card_prod, mul_inv_rev, mul_comm]

/-- A uniform finite tape table is exactly the independent uniform product. -/
theorem uniform_pi {I : Type*} [Fintype I] [DecidableEq I] [Nonempty A] :
    uniform (I → A) = independent (fun _ : I => uniform A) := by
  apply eq_of_weight_eq
  funext tapes
  simp [uniform, independent, Nat.cast_pow]

/-- A test can have arbitrary real output probabilities. Its admissibility is
separate and is never supplied by this type alias. -/
abbrev Test (A : Type*) := A → FiniteRealLaw Bool

noncomputable def kernelAcceptance (μ : FiniteRealLaw A) (test : Test A) : ℝ :=
  (μ.bind test).testAcceptance id

theorem kernelAcceptance_eq (μ : FiniteRealLaw A) (test : Test A) :
    μ.kernelAcceptance test = μ.expect (fun a => (test a).testAcceptance id) := by
  unfold kernelAcceptance testAcceptance prob
  rw [expect_bind]

theorem kernelAcceptance_bind (μ : FiniteRealLaw A) (K : A → FiniteRealLaw B)
    (test : Test B) :
    (μ.bind K).kernelAcceptance test = μ.kernelAcceptance (fun a => (K a).bind test) := by
  unfold kernelAcceptance
  rw [FiniteRealLaw.bind_assoc]

theorem kernelAcceptance_map (μ : FiniteRealLaw A) (g : A → B) (test : Test B) :
    (μ.map g).kernelAcceptance test = μ.kernelAcceptance (fun a => test (g a)) := by
  unfold kernelAcceptance
  rw [FiniteRealLaw.bind_map]

theorem kernelAcceptance_nonneg (μ : FiniteRealLaw A) (test : Test A) :
    0 ≤ μ.kernelAcceptance test :=
  (μ.bind test).prob_nonneg _

theorem kernelAcceptance_le_one (μ : FiniteRealLaw A) (test : Test A) :
    μ.kernelAcceptance test ≤ 1 :=
  (μ.bind test).prob_le_one _

theorem deterministic_kernelAcceptance (μ : FiniteRealLaw A) (test : A → Bool) :
    μ.kernelAcceptance (fun a => pure (test a)) = μ.testAcceptance test := by
  rw [kernelAcceptance_eq]
  unfold testAcceptance prob
  simp only [expect_pure]
  rfl

/-- A primitive comparison restricted to an explicitly chosen resource class.
Instantiating `allowed` and proving each concrete wrapped test belongs to it
are resource-accounting obligations, not extra cryptographic assumptions. -/
def KernelComparison (allowed : Test A → Prop) (rho : ℝ)
    (μ ν : FiniteRealLaw A) : Prop :=
  ∀ test, allowed test → |μ.kernelAcceptance test - ν.kernelAcceptance test| ≤ rho

end FiniteRealLaw

namespace ProductHybrid
open FiniteRealLaw

variable {length : Nat} {Tape Out : Type*} [Fintype Tape] [Fintype Out]

/-- Coordinate encoders share no coins: each consumes only its own fresh tape. -/
def vector (encode : Fin length → Tape → Out) (tapes : Fin length → Tape) :
    Fin length → Out := fun i => encode i (tapes i)

noncomputable def law (coins : FiniteRealLaw Tape) (encode : Fin length → Tape → Out) :
    FiniteRealLaw (Fin length → Out) := (coins.iid length).map (vector encode)

/-- The actual one-challenge wrapper samples a fresh full tape table, discards
its selected output, inserts the supplied challenge, then runs the full test. -/
noncomputable def challengeTest (coins : FiniteRealLaw Tape)
    (encode : Fin length → Tape → Out) (j : Fin length)
    (test : Test (Fin length → Out)) : Test Out := fun challenge =>
  (coins.iid length).bind (fun tapes =>
    test (Function.update (vector encode tapes) j challenge))

omit [Fintype Tape] [Fintype Out] in
theorem vector_update (encode : Fin length → Tape → Out) (j : Fin length)
    (tapes : Fin length → Tape) (r : Tape) :
    Function.update (vector encode tapes) j (encode j r) =
      vector encode (Function.update tapes j r) := by
  funext i
  by_cases h : i = j
  · subst i; simp [vector]
  · simp [vector, Function.update_of_ne h]

/-- Exact single-challenge simulation from an actual independent product law.
This applies to receiver keys, image-OT messages, and label-bit sender outputs. -/
theorem challenge_simulation (coins : FiniteRealLaw Tape)
    (encode : Fin length → Tape → Out) (j : Fin length)
    (test : Test (Fin length → Out)) :
    ((coins.map (encode j)).bind (challengeTest coins encode j test)) =
      (law coins encode).bind test := by
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind, expect_map, challengeTest, law]
  simp_rw [vector_update]
  exact OrientedSampler.Experiment.independent_resample_coordinate coins j
    (fun tapes => (test (vector encode tapes)).expect f)

omit [Fintype Out] in
/-- Overwriting one output erases any difference at that coordinate. -/
theorem challengeTest_congr (coins : FiniteRealLaw Tape)
    (encode encode' : Fin length → Tape → Out) (j : Fin length)
    (test : Test (Fin length → Out))
    (h : ∀ i, i ≠ j → encode i = encode' i) :
    challengeTest coins encode j test = challengeTest coins encode' j test := by
  funext challenge
  unfold challengeTest
  congr 1
  funext tapes
  congr 1
  funext i
  by_cases hij : i = j
  · subst i; simp
  · simp [Function.update_of_ne hij, vector, h i hij]

/-- A primitive comparison bounds one concrete coordinate replacement only
once the complete challenge wrapper has been certified resource-admissible. -/
theorem coordinate_comparison (coins : FiniteRealLaw Tape)
    (encode encode' : Fin length → Tape → Out) (j : Fin length)
    (test : Test (Fin length → Out)) (allowed : Test Out → Prop) (rho : ℝ)
    (hlocal : ∀ i, i ≠ j → encode i = encode' i)
    (hprimitive : KernelComparison allowed rho (coins.map (encode j))
      (coins.map (encode' j)))
    (hadmissible : allowed (challengeTest coins encode j test)) :
    |(law coins encode).kernelAcceptance test -
      (law coins encode').kernelAcceptance test| ≤ rho := by
  have h := hprimitive _ hadmissible
  unfold kernelAcceptance at h ⊢
  rw [challenge_simulation] at h
  rw [challengeTest_congr coins encode encode' j test hlocal,
    challenge_simulation] at h
  exact h

/-- Finite primitive-to-product hybrid composition. Both endpoints are actual
independent tape experiments. Every resource obligation names the full wrapper,
including all surrounding encryption calls and the final randomized test. -/
theorem composition (coins : FiniteRealLaw Tape)
    (encode : Nat → Fin length → Tape → Out) (test : Test (Fin length → Out))
    (allowed : Fin length → Test Out → Prop) (rho : Nat → ℝ)
    (hlocal : ∀ j : Fin length, ∀ i, i ≠ j → encode j.val i = encode (j.val + 1) i)
    (hprimitive : ∀ j : Fin length, KernelComparison (allowed j) (rho j.val)
      (coins.map (encode j.val j)) (coins.map (encode (j.val + 1) j)))
    (hadmissible : ∀ j : Fin length,
      allowed j (challengeTest coins (encode j.val) j test)) :
    |(law coins (encode length)).kernelAcceptance test -
      (law coins (encode 0)).kernelAcceptance test| ≤ ∑ j ∈ Finset.range length, rho j := by
  apply finite_hybrid_loss (fun n => (law coins (encode n)).kernelAcceptance test) rho length
  intro j hj
  have h := coordinate_comparison coins (encode j) (encode (j + 1)) ⟨j, hj⟩
    test (allowed ⟨j, hj⟩) (rho j) (hlocal ⟨j, hj⟩)
    (hprimitive ⟨j, hj⟩) (hadmissible ⟨j, hj⟩)
  simpa only [abs_sub_comm] using h

end ProductHybrid
end NuSeal
