import Theoretical.Primitives.OTSupportReductionSource
import Theoretical.Transfer.SparseRoleCoverage

/-!
# OR of every source-menu run, including dependent runs

The combiner enumerates its entire fixed finite menu. It never tests membership
in the unknown good-size set. The lower bound uses one good coordinate, and
zero soundness uses a union bound. Neither argument assumes independent solver
outcomes. A fresh independent execution is also constructed explicitly below.
-/
namespace NuSeal.OTSupportReduction
open FiniteRealLaw

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every bit is the result of running the original source check on that
coordinate's solver output. The receiver takes their computable finite OR. -/
def menuOr (bits : I → Bool) : Bool := decide (∃ i, bits i = true)

omit [DecidableEq I] in
theorem menuOr_iff (bits : I → Bool) : menuOr bits = true ↔ ∃ i, bits i = true := by
  simp [menuOr]

theorem menuOr_lower (law : FiniteRealLaw (I → Bool)) (i : I) :
    law.prob (fun bits => bits i = true) ≤ law.testAcceptance menuOr := by
  apply law.prob_mono
  intro bits hbits
  exact (menuOr_iff bits).mpr ⟨i, hbits⟩

theorem menuOr_zero (law : FiniteRealLaw (I → Bool))
    (hzero : ∀ i, law.prob (fun bits => bits i = true) = 0) :
    law.testAcceptance menuOr = 0 := by
  have h := law.prob_exists_le_sum (fun i bits => bits i = true)
  simp only [hzero, Finset.sum_const_zero] at h
  have heq : (fun bits : I → Bool => menuOr bits = true) = (fun bits => ∃ i, bits i = true) := by
    funext bits
    exact propext (menuOr_iff bits)
  unfold testAcceptance
  rw [heq]
  exact le_antisymm h (law.prob_nonneg _)

/-- Construct all independently refreshed checked solver runs. Its outcomes
are checks of actual samples, not guessed membership bits. -/
noncomputable def freshMenuRun {Source Out : I → Type*} [∀ i, Fintype (Out i)]
    (sources : ∀ i, Source i) (solve : ∀ i, Source i → FiniteRealLaw (Out i))
    (check : ∀ i, Source i → Out i → Bool) : FiniteRealLaw (I → Bool) :=
  independent (fun i => (solve i (sources i)).map (check i (sources i)))

theorem independent_coordinate_probability (laws : I → FiniteRealLaw Bool) (i : I) :
    (independent laws).prob (fun bits => bits i = true) =
      (laws i).prob (fun bit => bit = true) := by
  have hevent : (fun bits : I → Bool => bits i = true) =
      (fun bits => ∀ j, j = i → bits j = true) := by
    funext bits
    apply propext
    simp
  rw [hevent, prob_independent_all laws (fun j bit => j = i → bit = true)]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    unfold prob
    have heq : indicator (fun bit : Bool => j = i → bit = true) = (fun _ => (1 : ℝ)) := by
      funext bit
      simp [indicator, hji]
    rw [heq, expect_const]
  · simp

theorem freshMenuRun_coordinate {Source Out : I → Type*} [∀ i, Fintype (Out i)]
    (sources : ∀ i, Source i) (solve : ∀ i, Source i → FiniteRealLaw (Out i))
    (check : ∀ i, Source i → Out i → Bool) (i : I) :
    (freshMenuRun sources solve check).prob (fun bits => bits i = true) =
      (solve i (sources i)).testAcceptance (check i (sources i)) := by
  rw [freshMenuRun, independent_coordinate_probability, prob_map]
  rfl

noncomputable def menuAcceptance {RT K : Type*} [Fintype RT] [Fintype K]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (run : K → FiniteRealLaw (I → Bool)) (choice : Bool) : ℝ :=
  (experiment tapeLaw firstMessage run choice).testAcceptance (fun outcome => menuOr outcome.2)

noncomputable def menuGap {RT K : Type*} [Fintype RT] [Fintype K]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (run : K → FiniteRealLaw (I → Bool)) : ℝ :=
  menuAcceptance tapeLaw firstMessage run false - menuAcceptance tapeLaw firstMessage run true

theorem menuAcceptance_eq_expect {RT K : Type*} [Fintype RT] [Fintype K]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (run : K → FiniteRealLaw (I → Bool)) (choice : Bool) :
    menuAcceptance tapeLaw firstMessage run choice =
      tapeLaw.expect (fun tape => (run (firstMessage choice tape)).testAcceptance menuOr) := by
  unfold menuAcceptance experiment challengeLaw testAcceptance
  rw [prob_joint, expect_map]

/-- A different successful coordinate can even be used at each challenge tape.
Only its marginal lower bound is needed; all correlations remain allowed. -/
theorem menu_false_lower {RT K : Type*} [Fintype RT] [Fintype K]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (run : K → FiniteRealLaw (I → Bool)) (rate : ℝ)
    (hgood : ∀ tape, ∃ i, rate ≤ (run (firstMessage false tape)).prob (fun bits => bits i = true)) :
    rate ≤ menuAcceptance tapeLaw firstMessage run false := by
  rw [menuAcceptance_eq_expect]
  have hpoint : ∀ tape, rate ≤ (run (firstMessage false tape)).testAcceptance menuOr := by
    intro tape
    obtain ⟨i, hi⟩ := hgood tape
    exact le_trans hi (menuOr_lower _ i)
  have h := tapeLaw.expect_mono hpoint
  simpa only [expect_const] using h

theorem menu_true_zero {RT K : Type*} [Fintype RT] [Fintype K]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (run : K → FiniteRealLaw (I → Bool))
    (hzero : ∀ tape i, (run (firstMessage true tape)).prob (fun bits => bits i = true) = 0) :
    menuAcceptance tapeLaw firstMessage run true = 0 := by
  rw [menuAcceptance_eq_expect]
  have hz : ∀ tape, (run (firstMessage true tape)).testAcceptance menuOr = 0 :=
    fun tape => menuOr_zero _ (hzero tape)
  simp only [hz, expect_const]

/-- Coordinate laws are the only contract of a possibly correlated menu runner. -/
def MenuRefines {K : Type*} {Source Out : I → Type*} [∀ i, Fintype (Out i)]
    (reduce : ∀ i, K → Source i) (solve : ∀ i, Source i → FiniteRealLaw (Out i))
    (check : ∀ i, Source i → Out i → Bool) (run : K → FiniteRealLaw (I → Bool)) : Prop :=
  ∀ key i, (run key).prob (fun bits => bits i = true) =
    (solve i (reduce i key)).testAcceptance (check i (reduce i key))

theorem freshMenuRun_refines {K : Type*} {Source Out : I → Type*} [∀ i, Fintype (Out i)]
    (reduce : ∀ i, K → Source i) (solve : ∀ i, Source i → FiniteRealLaw (Out i))
    (check : ∀ i, Source i → Out i → Bool) :
    MenuRefines reduce solve check (fun key => freshMenuRun (fun i => reduce i key) solve check) := by
  intro key i
  exact freshMenuRun_coordinate _ _ _ i

/-- NO checking converts pointwise rejection into probability zero without
requiring any restriction on a solver's candidate distribution. -/
theorem checkAcceptance_zero {Out : Type*} [Fintype Out] (law : FiniteRealLaw Out)
    (check : Out → Bool) (hzero : ∀ out, check out = false) : law.testAcceptance check = 0 := by
  unfold testAcceptance prob
  have heq : indicator (fun out => check out = true) = (fun _ => (0 : ℝ)) := by
    funext out
    simp [indicator, hzero out]
  rw [heq, expect_const]

/-- The full source-menu constant gap, for arbitrary correlations among runs.
Only one index has to have a successful YES solver; every index has a sound
map and the unchanged original source check. -/
theorem source_menu_acceptance_laws {r k cap : Nat} {ST V : Type*}
    [Fintype ST] [Nonempty ST] [Fintype V]
    (ot : CircuitOT r k cap ST V) (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.toOT.SenderBound allowed rho) (hrho : rho < 1)
    (hdecoder : ∀ choice receiver, allowed (ot.decode choice receiver))
    (tapeLaw : FiniteRealLaw (Bits r)) (size : I → Nat) (hsize : ∀ i, 16 ≤ size i)
    (maps : ∀ i, SourceMapData r k cap (size i))
    (hsound : ∀ i, (maps i).Sound) (hbinary : ∀ i, (maps i).Binary)
    (solve : ∀ i, SourceMatrix (size i) → FiniteRealLaw (SourceOutput (size i) (hsize i)))
    (run : Bits k → FiniteRealLaw (I → Bool))
    (hrefines : MenuRefines (fun i => (maps i).reduce ot.firstCircuit) solve
      (fun i => originalCheck (size i) (hsize i)) run)
    (good : I) (hcomplete : (maps good).Complete)
    (hsolver : SolverYes (size good) (hsize good) (solve good)) :
    (2 / 3 : ℝ) ≤ menuAcceptance tapeLaw ot.toOT.first run false ∧
      menuAcceptance tapeLaw ot.toOT.first run true = 0 := by
  have hlo : (2 / 3 : ℝ) ≤ menuAcceptance tapeLaw ot.toOT.first run false := by
    apply menu_false_lower
    intro tape
    refine ⟨good, ?_⟩
    rw [hrefines]
    exact hsolver _ (hbinary good _) ((maps good).yes_of_member hcomplete _
      (choice_zero_member ot.firstCircuit tape))
  have hzero : menuAcceptance tapeLaw ot.toOT.first run true = 0 := by
    apply menu_true_zero
    intro tape i
    rw [hrefines]
    apply checkAcceptance_zero
    intro out
    exact originalCheck_no _ _ _ (hbinary i _) ((maps i).no_of_not_member (hsound i) _
      (choice_one_not_member ot allowed rho hsecurity hrho hdecoder tape)) out
  exact ⟨hlo, hzero⟩

/-- The actual menu acceptance laws imply its receiver distinguishing gap. -/
theorem source_menu_constant_gap {r k cap : Nat} {ST V : Type*}
    [Fintype ST] [Nonempty ST] [Fintype V]
    (ot : CircuitOT r k cap ST V) (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.toOT.SenderBound allowed rho) (hrho : rho < 1)
    (hdecoder : ∀ choice receiver, allowed (ot.decode choice receiver))
    (tapeLaw : FiniteRealLaw (Bits r)) (size : I → Nat) (hsize : ∀ i, 16 ≤ size i)
    (maps : ∀ i, SourceMapData r k cap (size i))
    (hsound : ∀ i, (maps i).Sound) (hbinary : ∀ i, (maps i).Binary)
    (solve : ∀ i, SourceMatrix (size i) → FiniteRealLaw (SourceOutput (size i) (hsize i)))
    (run : Bits k → FiniteRealLaw (I → Bool))
    (hrefines : MenuRefines (fun i => (maps i).reduce ot.firstCircuit) solve
      (fun i => originalCheck (size i) (hsize i)) run)
    (good : I) (hcomplete : (maps good).Complete)
    (hsolver : SolverYes (size good) (hsize good) (solve good)) :
    (2 / 3 : ℝ) ≤ |menuGap tapeLaw ot.toOT.first run| := by
  have h := source_menu_acceptance_laws ot allowed rho hsecurity hrho hdecoder
    tapeLaw size hsize maps hsound hbinary solve run hrefines good hcomplete hsolver
  unfold menuGap
  rw [h.2, sub_zero]
  exact le_trans h.1 (le_abs_self _)

end NuSeal.OTSupportReduction
