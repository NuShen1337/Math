import Theoretical.Bounds.NativeGapRecovery
import Theoretical.Bounds.NativeWorkLowerBound

/-! Stretched-exponential advantage for the actual classical native CCA2 game. -/
noncomputable section
namespace NuSeal.NativeWork
open EncodedOracleDAG WrapperResources EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds
open EncodedOriginalNativeEvaluator EncodedOriginalInstantiatedConfiguration NativeCCA
open Exploration.SeededSourceMapCompatibility NativePaddingDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
attribute [local irreducible] Exploration.SupportRegCSPBridge.uniformPadding Complexity.growthExp Complexity.algF
local instance (n : ℕ) : NeZero (max 1 n) := ⟨by omega⟩

open Complexity Exploration.SupportRegCSPBridge in
/-- Padding degree of the same support maps used by the final receiver test. -/
theorem instantiated_degree (u : ℕ) : degree u = max 1
    (4*u*repetitions*uniformPadding.poly.natDegree*(growthExp algF algHd+1)) :=
  degree_formula u repetitions _ _

variable {width : ℕ → ℕ}
  (obf : ClassicalOracleBackend.Family (fun l => 3*UniversalNand.descriptionBits (l+1) (l+3)) width)
  (poly : ClassicalOracleBackend.PolynomialFamily obf)
  (ev : EvaluatorFamily (IOFamily.standard obf poly)) (ot : OTFamily)
variable {σI σO τI τO : ℝ} (so : OTPrivacy ot σO)
  (ss : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).sourceRole σI)
  (sg : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).gcRole σI)
  (ds : DecaysOn ActualRoleLegalIndex τO so.senderGap) (dr : DecaysOn ActualRoleLegalIndex τO so.receiverGap)
  (di : DecaysOn (fun l => l ∈ actualRoleIndices (configuration obf poly ev ot).sourceRole) τI ss.gap)
  (dg : DecaysOn (fun l => l ∈ actualRoleIndices (configuration obf poly ev ot).gcRole) τI sg.gap)
  (perfect : ev.Perfect)

include ds dr di dg perfect in
/-- The cutoff precedes the choice of the finite adversary at each legal index. -/
theorem cca2_stretched_of_first_size {δ ξ : ℝ} (H u : ℕ)
    (fit : ∀ n, let f := (ot.image n).firstCircuit.val
      f.gates + f.wires + ot.keyWidth n + 2 ≤ H*(n+1)^u)
    (hδ : 0 < δ) (hξ : 0 < ξ) (h1 : max δ ξ < 1) (hi : max δ ξ < σI)
    (ho : (degree u : ℝ)*max δ ξ < σO) (hI : ξ < τI) (hO : ξ < τO) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ∀ legal : ActualRoleLegalIndex n, ∀ a : Stages obf poly ev ot n,
      a.work ≤ cap δ n → Stages.gap a legal.1 < stretched ξ n := by
  let w := max δ ξ
  have hw : 0 < w := hδ.trans_le (le_max_left _ _)
  have hd : 1 ≤ degree u := le_max_left _ _
  have hd' : (1:ℝ) ≤ degree u := by exact_mod_cast hd
  have hot := (le_mul_of_one_le_left hw.le hd').trans_lt ho
  obtain ⟨_,maps⟩ := Classical.choose_spec constructed_band
  obtain ⟨C,A,j,hC,hm⟩ := maps ot H u fit
  suffices strict : ∃ cutoff, ∀ n, cutoff ≤ n → ∀ legal : ActualRoleLegalIndex n, ∀ a : Stages obf poly ev ot n,
      stretched ξ n ≤ Stages.gap a legal.1 → cap δ n < a.work by
    obtain ⟨c,hc⟩ := strict
    exact ⟨c,fun n hn legal a small => lt_of_not_ge (fun gap => (not_lt_of_ge small) (hc n hn legal a gap))⟩
  apply pointwise_of_family obf poly ev ot δ (stretched ξ)
  rintro family ⟨p,hp⟩
  let a₀ := fun n => (family n).first
  let a₁ := fun n => (family n).second
  have hwork : Within (scale w) (SourceFamily.stageWork obf poly ev ot a₀ a₁) :=
    ⟨p,fun n => (hp n).trans (p.eval_mono (scale_le_scale hδ (le_max_left δ ξ) n))⟩
  obtain ⟨z,c,checked⟩ := SourceFamily.stretched_solver obf poly ev ot a₀ a₁ hξ hw (le_max_right δ ξ)
    h1 hwork hi hot hI hO so ss sg ds dr di dg perfect
  let good n := stretched ξ n ≤ SourceCCA.advantage obf poly ev ot a₀ a₁ n
  obtain ⟨m,no⟩ := exclude ot hw so (C := C) (d := degree u) (A := A) (j := j)
    (by omega) hd ho hm good z c _ checked
  refine ⟨m,fun n hn legal => ?_⟩
  have below := lt_of_not_ge (no n hn legal)
  change SourceCCA.advantage obf poly ev ot a₀ a₁ n < stretched ξ n at below
  rw [SourceCCA.advantage,dite_eq_left legal.1] at below
  exact below

include ds dr di dg perfect in
/-- K.2 with the native OT circuit's own polynomial envelope, independent
size and gap exponents, and the actual honest-key CCA2 half-gap. -/
theorem cca2_stretched {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) (h1 : max δ ξ < 1)
    (hi : max δ ξ < σI) (ho : (degree (firstSize ot).degree : ℝ)*max δ ξ < σO)
    (hI : ξ < τI) (hO : ξ < τO) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ∀ legal : ActualRoleLegalIndex n, ∀ a : Stages obf poly ev ot n,
      a.work ≤ cap δ n → Stages.gap a legal.1 < stretched ξ n :=
  cca2_stretched_of_first_size obf poly ev ot so ss sg ds dr di dg perfect _ _ (first_fits ot)
    hδ hξ h1 hi ho hI hO

/-- The strict range of the proven estimates in terms of the two requested exponents. -/
theorem exponent_region {d σI σO τI τO δ ξ : ℝ} (hd : 0 < d) :
    (max δ ξ < 1 ∧ max δ ξ < σI ∧ d*max δ ξ < σO ∧ ξ < τI ∧ ξ < τO) ↔
      (δ < min 1 (min σI (σO/d)) ∧ ξ < min (min 1 (min σI (σO/d))) (min τI τO)) := by
  rw [mul_comm d, ← lt_div_iff₀ hd]
  simp only [max_lt_iff,lt_min_iff]
  tauto

/-- For a common size and gap exponent the padded OT inequality suffices. -/
theorem cca2_stretched_common {σ δ ξ : ℝ} (so' : OTPrivacy ot σ)
    (ss' : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).sourceRole σ)
    (sg' : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).gcRole σ)
    (ds' : DecaysOn ActualRoleLegalIndex σ so'.senderGap) (dr' : DecaysOn ActualRoleLegalIndex σ so'.receiverGap)
    (di' : DecaysOn (fun l => l ∈ actualRoleIndices (configuration obf poly ev ot).sourceRole) σ ss'.gap)
    (dg' : DecaysOn (fun l => l ∈ actualRoleIndices (configuration obf poly ev ot).gcRole) σ sg'.gap)
    (he : ev.Perfect) (hs : σ ≤ 1) (hδ : 0 < δ) (hξ : 0 < ξ)
    (h : (degree (firstSize ot).degree : ℝ)*max δ ξ < σ) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ∀ legal : ActualRoleLegalIndex n, ∀ a : Stages obf poly ev ot n,
      a.work ≤ cap δ n → Stages.gap a legal.1 < stretched ξ n := by
  have hd : 1 ≤ degree (firstSize ot).degree := le_max_left _ _
  have hmax := (le_mul_of_one_le_left (hδ.trans_le (le_max_left δ ξ)).le
    (show (1:ℝ) ≤ degree (firstSize ot).degree by exact_mod_cast hd)).trans_lt h
  exact cca2_stretched obf poly ev ot so' ss' sg' ds' dr' di' dg' he hδ hξ (hmax.trans_le hs) hmax h
    ((le_max_right δ ξ).trans_lt hmax) ((le_max_right δ ξ).trans_lt hmax)

end NuSeal.NativeWork

#print axioms NuSeal.NativeWork.cca2_stretched
#print axioms NuSeal.NativeWork.cca2_stretched_common
