import Theoretical.Bounds.NativeWorkRecovery
import Theoretical.Bounds.NativeWorkPrivacy

noncomputable section
namespace NuSeal.NativeCCA.SourceFamily
open EncodedOracleDAG FiniteRealLaw WrapperResources NativeWork Filter
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
local instance (n : ℕ) : NeZero (max 1 n) := ⟨by omega⟩

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
  {contextWidth stateWidth : Nat → Nat}
  (source0 : ∀ N, SamplingTwoStage.First (SourceFamily.encryption obfuscate hObfuscate evaluator ot N)
    (max 1 N) N (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (SourceFamily.encryption obfuscate hObfuscate evaluator ot N)
    (max 1 N) N (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
variable {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
  (hw : Within (scale δ) (stageWork obfuscate hObfuscate evaluator ot source0 source1))

include hδ hδ1 hw in
theorem staged_loss : Negligible (SourceCCA.loss obfuscate hObfuscate evaluator ot source0 source1) := by
  intro k
  let Q n := Frontend.publicCalls (source0 n).program + Frontend.publicCalls (source1 n).program
  let D n := Frontend.decryptCalls (source0 n).program + Frontend.decryptCalls (source1 n).program
  have hQ : Within (scale δ) Q := hw.mono fun n => by
    dsimp [Q,stageWork]
    have := Frontend.publicCalls_le (source0 n).program
    have := Frontend.publicCalls_le (source1 n).program
    omega
  have hD : Within (scale δ) D := hw.mono fun n => by
    dsimp [D,stageWork]
    have := Frontend.decryptCalls_le (source0 n).program
    have := Frontend.decryptCalls_le (source1 n).program
    omega
  have hid := Within.of_poly (le_scale δ) (show PolynomiallyBounded (fun n : ℕ => n) from ⟨⟨1,1⟩,fun n => by simp [Monomial.eval]⟩)
  have one := Within.of_poly (le_scale δ) (polynomiallyBounded_const 1)
  have hpow := Within.of_poly (le_scale δ) (show PolynomiallyBounded (fun n : ℕ => (n+1)^k) from
    ⟨⟨1,k⟩,fun n => by simp [Monomial.eval]⟩)
  obtain ⟨p,hp⟩ := ((hQ.add ((hQ.add one).mul hid)).add hD).mul hpow
  obtain ⟨cut,hcut⟩ := eventually_atTop.mp (local_fit p hδ hδ1)
  refine ⟨max 1 cut,fun n hn => ?_⟩
  have h1 := (le_max_left 1 cut).trans hn
  have hc := (hp n).trans (hcut n ((le_max_right 1 cut).trans hn))
  have he : (Q n + (Q n+1)*n + D n)*(n+1)^k ≤ 2^n := by
    have hfloor : ⌊(2:ℝ)^n⌋₊ = (2:ℕ)^n := by
      rw [show (2:ℝ)^n = ((2^n : ℕ):ℝ) by norm_cast, Nat.floor_natCast]
    simpa [cap, Real.rpow_natCast, hfloor] using hc
  have hr : (((Q n:ℝ) + (Q n+1)*n + D n)*((n:ℝ)+1)^k) ≤ (2:ℝ)^n := by exact_mod_cast he
  change |SourceCCA.loss obfuscate hObfuscate evaluator ot source0 source1 n| ≤ 1/((n:ℝ)+1)^k
  rw [abs_of_nonneg (SourceAsymptotic.loss_nonneg ..)]
  unfold SourceCCA.loss SourceTransport.loss
  change (Q n : ℝ)/2^(max 1 n) + ((Q n+1 : ℕ):ℝ)*(max 1 n : ℕ)*((2:ℝ)^n)⁻¹ + (D n : ℝ)*((2:ℝ)^n)⁻¹ ≤ _
  rw [max_eq_right h1]
  push_cast
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp
  nlinarith only [hr]

include hδ hδ1 hw in
theorem staged_threshold (b d : ℕ) (hb : 0 < b) :
    ∃ cutoff, ∀ N, cutoff ≤ N → 16 ≤ N →
      2 * (max 1 N : Nat) * (inverseThreshold (4*b) (d+1) N : ℝ) +
        SourceCCA.loss obfuscate hObfuscate evaluator ot source0 source1 N ≤ inverseThreshold b d N := by
  have hloss := staged_loss obfuscate hObfuscate evaluator ot source0 source1 hδ hδ1 hw
  obtain ⟨cutoff, hsmall⟩ := AsymptoticBudgets.eventually_le_inverse hloss (2*b) d (by omega)
  refine ⟨cutoff, fun N hlarge hN => ?_⟩
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hscale : 2 * (N : ℝ) * (inverseThreshold (4*b) (d+1) N : ℝ) ≤
      (inverseThreshold b d N : ℝ) / 2 := calc
    _ ≤ 2 * ((N : ℝ)+1) * (inverseThreshold (4*b) (d+1) N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by exact_mod_cast
        (inverseThreshold_pos (4*b) (d+1) N (by omega)).le)
    _ = _ := by
      unfold inverseThreshold
      push_cast
      rw [pow_succ]
      field_simp
      ring
  have hhalf := hsmall N hlarge
  rw [max_eq_right (by omega : 1 ≤ N)]
  refine (add_le_add hscale hhalf).trans_eq ?_
  unfold inverseThreshold
  push_cast
  ring

include hδ hδ1 hw in
theorem charged_cca_source {σIO σOT : ℝ} (hio : δ < σIO) (hot : δ < σOT)
    (so : OTPrivacy ot σOT)
    (ss : IOPrivacy (IOFamily.standard obfuscate hObfuscate) (configuration obfuscate hObfuscate evaluator ot).sourceRole σIO)
    (sg : IOPrivacy (IOFamily.standard obfuscate hObfuscate) (configuration obfuscate hObfuscate evaluator ot).gcRole σIO)
    (perfect : evaluator.Perfect) (b e : ℕ) (hb : 0 < b) :
    let solve := SourceMain.solver obfuscate hObfuscate evaluator ot source0 source1 perfect (4*b) (e+1) (by omega)
    ∃ z : Monomial, ∃ cutoff, ∀ N (hN : 16 ≤ N),
      (solve N hN).measuredResource ≤ z.eval (scale δ N) ∧
      EncodedOTSupportMenu.SolverNo hN (QuantumOracleBackend.fromClassical (solve N hN)) ∧
      (ActualRoleLegalIndex N → cutoff ≤ N →
        (inverseThreshold b e N : ℝ) ≤ SourceCCA.advantage obfuscate hObfuscate evaluator ot source0 source1 N →
        EncodedOTSupportMenu.SolverYes hN (QuantumOracleBackend.fromClassical (solve N hN))) := by
  let coord := SourceCCA.coordinate obfuscate hObfuscate evaluator ot source0 source1 perfect
  let cfg := configuration obfuscate hObfuscate evaluator ot
  have lowers := roles_lower obfuscate hObfuscate evaluator ot
  have seed := Within.of_poly (le_scale δ) (show PolynomiallyBounded (fun N : ℕ => max 1 N) from ⟨⟨1,1⟩,fun n => by simp [Monomial.eval]⟩)
  obtain ⟨q,z,hz,success⟩ := recovery_prices obfuscate hObfuscate evaluator ot source0 source1 coord
    (scale_injective hδ.le) (le_scale δ) seed hw (4*b) (e+1) (by omega)
  obtain ⟨a,ha⟩ := success so.senderGap so.receiverGap so.senderGap so.receiverGap
    (fun n => sg.gap (cfg.gcRole n)) (fun n => ss.gap (cfg.sourceRole n)) so.senderDecay so.receiverDecay so.senderDecay so.receiverDecay
    (negligible_role_transfer sg.decay cfg.gcRole 0 (fun n _ => (lowers n).2.2.2))
    (negligible_role_transfer ss.decay cfg.sourceRole 0 (fun n _ => (lowers n).1))
  obtain ⟨m,hm⟩ := staged_threshold obfuscate hObfuscate evaluator ot source0 source1 hδ hδ1 hw b e hb
  obtain ⟨l,hl⟩ := eventually_atTop.mp ((local_fit q hδ hio).and (local_fit q hδ hot))
  refine ⟨z,max a (max m l),fun N hN => ⟨hz N hN,solver_no _ _ _ _ _ _ coord _ _ _ N hN,?_⟩⟩
  intro legal large gap
  obtain ⟨fitI,fitO⟩ := hl N (by omega)
  let bound := Monomial.const (q.eval (scale δ N))
  have sec := priced_security obfuscate hObfuscate evaluator ot source0 source1 coord so ss sg perfect N hN legal bound
    (by simpa [bound] using fitO)
    (by simpa [bound] using fitI.trans (cap_mono (hδ.trans hio).le (lowers N).1))
    (by simpa [bound] using fitI.trans (cap_mono (hδ.trans hio).le (lowers N).2.2.2))
  have bit := SourceCCA.cpa_threshold obfuscate hObfuscate evaluator ot source0 source1 perfect N hN _
    ((hm N (by omega) hN).trans gap)
  apply EncodedOTSupportMenu.solverYes_of_original_success
  intro input yes
  rw [QuantumOracleBackend.fromClassical_law]
  exact ha N hN legal (by omega) sec bit input yes

end NuSeal.NativeCCA.SourceFamily
