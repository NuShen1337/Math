import Theoretical.Bounds.NativeWorkLowerBound

/-! Quantitative security of the ordinary bit challenge on the honest key law. -/
noncomputable section

namespace NuSeal.NativeWork

open EncodedOracleDAG WrapperResources ClassicalOracleBackend EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds
  EncodedOriginalNativeEvaluator EncodedOriginalInstantiatedConfiguration NativeCCA
  NativeCCA.SourceFamily Exploration.SeededSourceMapCompatibility NativePaddingDegree Filter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

abbrev BitStages (p c : ℕ) := Σ s : ℕ, EncodedINDClassical.Adversary p c s

/-- Random tapes, retained state and NAND gates are charged in both stages.
Public and ciphertext widths are fixed by the honest scheme. -/
def BitStages.work {p c : ℕ} (a : BitStages p c) : ℕ :=
  a.1 + a.2.first.coins + a.2.second.coins + a.2.first.circuit.gates + a.2.second.circuit.gates

def BitStages.idle (p c : ℕ) : BitStages p c :=
  ⟨0, ResponseINDAdapter.adversary
    ⟨1, (Gates.constant false).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd (p+c))⟩⟩

theorem BitStages.idle_work (p c : ℕ) : (BitStages.idle p c).work = 10 := by
  simp [BitStages.idle, BitStages.work, ResponseINDAdapter.adversary, ResponseINDAdapter.first, Gates.constantCost]

variable {codeWidth : Nat → Nat}
  (obf : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) codeWidth)
  (poly : ClassicalOracleBackend.PolynomialFamily obf)
  (ev : EvaluatorFamily (IOFamily.standard obf poly)) (ot : OTFamily)

local notation "pub" => (publicWidth obf poly ev ot)
local notation "ct" => (cipherWidth obf poly ev ot)

private def bitFamilyAt (n : ℕ) (a : BitStages (pub n+0) (ct n)) (i : ℕ) :
    BitStages (pub i+0) (ct i) :=
  if h : n = i then h ▸ a else BitStages.idle (pub i+0) (ct i)

private theorem bitFamilyAt_self (n : ℕ) (a : BitStages (pub n+0) (ct n)) :
    bitFamilyAt obf poly ev ot n a n = a := by
  unfold bitFamilyAt
  rw [dite_eq_left (Eq.refl n)]

def bitGap (n : ℕ) (a : BitStages (pub n+0) (ct n)) : ℝ :=
  |EncodedINDClassicalNative.Family.advantage obf poly ev ot
    (fun i => (bitFamilyAt obf poly ev ot n a i).2) n|

/-- At a fixed index the IND law uses only the two circuits for that index. -/
theorem bitGap_eq (a : ∀ n, BitStages (pub n+0) (ct n)) (n : ℕ) :
    bitGap obf poly ev ot n (a n) =
      |EncodedINDClassicalNative.Family.advantage obf poly ev ot (fun i => (a i).2) n| := by
  by_cases hn : 16 ≤ n
  · unfold bitGap EncodedINDClassicalNative.Family.advantage
    rw [dite_eq_left hn, dite_eq_left hn]
    unfold EncodedINDClassicalNative.Family.advantageAt
      EncodedINDClassicalNative.Family.originalData EncodedINDClassicalNative.Family.originalAttack
      EncodedINDClassicalNative.Family.baseData EncodedINDClassicalNative.Family.programs
      EncodedClassicalOriginalNativeMain.programs
    dsimp only
    rw [bitFamilyAt_self obf poly ev ot n (a n)]
  · simp only [bitGap, EncodedINDClassicalNative.Family.advantage, dite_eq_right hn]

theorem bit_ind_family (a : ∀ n, BitStages (pub n+0) (ct n))
    {δ σIO σOT : ℝ}
    (so : OTPrivacy ot σOT)
    (ss : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).sourceRole σIO)
    (sg : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).gcRole σIO)
    (perfect : ev.Perfect)
    (hδ : 0 < δ) (hio : δ < σIO) (hex : (degree (firstSize ot).degree : ℝ)*δ < σOT)
    (hw : Within (scale δ) (fun n => (a n).work)) (b e : ℕ) (hb : 0 < b) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ActualRoleLegalIndex n →
      bitGap obf poly ev ot n (a n) < inverseThreshold b e n := by
  let W := scale δ
  let i := indexAt W
  let A := fun n => (a n).2
  let cfg := configuration obf poly ev ot
  have hi := scale_injective hδ.le
  have lift {f : ℕ → ℕ} (hf : Within W f) : PolynomiallyBounded (fun m => f (i m)) :=
    (within_iff_reindexed hi).mp hf
  have shape {f : ℕ → ℕ} (h : ∀ n, f n ≤ (a n).work) := lift (hw.mono h)
  have henc := EquivalentKeyRecoveryNativeData.encryption_polynomial obf poly ev ot
  have hpub : PolynomiallyBounded (fun n => pub n+0) :=
    polynomiallyBounded_of_le henc fun n => by
      dsimp only [ClassicalOracleBackend.measuredResource, EquivalentKeyRecoveryNativeData.publicWidth,
        EquivalentKeyRecoveryNativeData.ciphertextWidth, SourceFamily.publicWidth, SourceFamily.cipherWidth]
      omega
  have hct : PolynomiallyBounded ct :=
    polynomiallyBounded_of_le henc fun n => by
      dsimp only [ClassicalOracleBackend.measuredResource, EquivalentKeyRecoveryNativeData.publicWidth,
        EquivalentKeyRecoveryNativeData.ciphertextWidth, SourceFamily.publicWidth, SourceFamily.cipherWidth]
      omega
  have hp := lift (Within.of_poly (le_scale δ) hpub)
  have hc := lift (Within.of_poly (le_scale δ) hct)
  have hs : PolynomiallyBounded (fun m => (a (i m)).1) :=
    shape (f := fun n => (a n).1) fun n => by dsimp [BitStages.work]; omega
  have hA : EncodedINDClassical.Adversary.Polynomial (fun m => A (i m)) := by
    refine ⟨hp,hc,hs,?_,?_⟩
    · apply ClassicalOracleBackend.polynomialFamily_of_dimensions _ hp
      · exact shape (f := fun n => (a n).2.first.coins) fun n => by dsimp [BitStages.work]; omega
      · exact polynomiallyBounded_add (polynomiallyBounded_const 2) hs
      · exact shape (f := fun n => (a n).2.first.circuit.gates) fun n => by dsimp [BitStages.work]; omega
    · apply ClassicalOracleBackend.polynomialFamily_of_dimensions _
        (polynomiallyBounded_add (polynomiallyBounded_add hp hs) hc)
      · exact shape (f := fun n => (a n).2.second.coins) fun n => by dsimp [BitStages.work]; omega
      · exact polynomiallyBounded_const 1
      · exact shape (f := fun n => (a n).2.second.circuit.gates) fun n => by dsimp [BitStages.work]; omega
  let prog := EncodedINDClassicalNative.Family.programs obf poly ev ot
    (EncodedINDClassicalNative.Family.fresh obf poly ev ot A)
  have hH : Within W (fun n => (prog n).adversary.measuredResource) :=
    Within.of_poly (le_scale δ) (EncodedINDClassical.emptyDescription_polynomial _ hpub)
  have hF : Within W (fun n => (prog n).fresh.measuredResource) :=
    (within_iff_reindexed hi).2 (EncodedINDClassical.Adversary.orientedFresh_polynomial _ hA
      (fun m => EncodedINDClassicalNative.Family.sign obf poly ev ot A (i m)))
  have hd : 1 ≤ degree (firstSize ot).degree := le_max_left _ _
  have hd' : (1:ℝ) ≤ degree (firstSize ot).degree := by exact_mod_cast hd
  have hot := (le_mul_of_one_le_left hδ.le hd').trans_lt hex
  obtain ⟨q,z,hz,success⟩ := recovery_ind_prices obf poly ev ot A (le_scale δ) hH hF b e hb
  have lowers := roles_lower obf poly ev ot
  obtain ⟨start,run⟩ := success so.senderGap so.receiverGap so.senderGap so.receiverGap
    (fun n => sg.gap (cfg.gcRole n)) (fun n => ss.gap (cfg.sourceRole n))
    so.senderDecay so.receiverDecay so.senderDecay so.receiverDecay
    (negligible_role_transfer sg.decay cfg.gcRole 0 (fun n _ => (lowers n).2.2.2))
    (negligible_role_transfer ss.decay cfg.sourceRole 0 (fun n _ => (lowers n).1))
  obtain ⟨fit,fitAt⟩ := eventually_atTop.mp ((local_fit q hδ hio).and (local_fit q hδ hot))
  obtain ⟨_,maps⟩ := Classical.choose_spec constructed_band
  obtain ⟨C,K,j,hC,hm⟩ := maps ot (firstSize ot).coefficient (firstSize ot).degree (first_fits ot)
  let good (n : ℕ) := (inverseThreshold b e n : ℝ) ≤ bitGap obf poly ev ot n (a n)
  let solve := indSolver obf poly ev ot A b e hb
  have hsolve n (hN : 16 ≤ n) : (solve n hN).measuredResource ≤ z.eval (W n) ∧
      EncodedOTSupportMenu.SolverNo hN (QuantumOracleBackend.fromClassical (solve n hN)) ∧
      (ActualRoleLegalIndex n → max start fit ≤ n → good n →
        EncodedOTSupportMenu.SolverYes hN (QuantumOracleBackend.fromClassical (solve n hN))) := by
    refine ⟨hz n hN, ?_, ?_⟩
    · exact EncodedClassicalOriginalConditionalMain.solver_no (graph obf poly ev ot)
        (fun n => ot.programs (otRole n)) (fun n => ot.correct (otRole n)) prog
        (EncodedINDClassicalNative.Family.source obf poly ev ot) (fun n => ot.correct (otRole n))
        (2*b) e b e (by omega) n hN
    · intro legal large gap
      obtain ⟨fitI,fitO⟩ := fitAt n (by omega)
      let bound := Monomial.const (q.eval (W n))
      have sec := priced_ind_security obf poly ev ot A so ss sg perfect n hN legal bound
        (by simpa [bound] using fitO)
        (by simpa [bound] using fitI.trans (cap_mono (hδ.trans hio).le (lowers n).1))
        (by simpa [bound] using fitI.trans (cap_mono (hδ.trans hio).le (lowers n).2.2.2))
      apply EncodedOTSupportMenu.solverYes_of_original_success
      intro input yes
      rw [QuantumOracleBackend.fromClassical_law]
      exact run n hN legal (by omega) sec ((bitGap_eq obf poly ev ot a n) ▸ gap) input yes
  obtain ⟨cut,hcut⟩ := exclude ot hδ so (C := C) (d := degree (firstSize ot).degree)
    (A := K) (j := j) (by omega) hd hex hm good z (max start fit) solve hsolve
  exact ⟨cut,fun n large legal => lt_of_not_ge (hcut n large legal)⟩

/-- Pointwise lower bound for the ordinary honest-key IND game. -/
theorem bit_ind_lower_bound {δ σIO σOT : ℝ}
    (so : OTPrivacy ot σOT)
    (ss : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).sourceRole σIO)
    (sg : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).gcRole σIO)
    (perfect : ev.Perfect)
    (hδ : 0 < δ) (hio : δ < σIO) (hex : (degree (firstSize ot).degree : ℝ)*δ < σOT)
    (b e : ℕ) (hb : 0 < b) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ActualRoleLegalIndex n → ∀ a : BitStages (pub n+0) (ct n),
      (inverseThreshold b e n : ℝ) ≤ bitGap obf poly ev ot n a → cap δ n < a.work := by
  classical
  let bad (n : ℕ) := ∃ a : BitStages (pub n+0) (ct n), a.work ≤ cap δ n ∧
    (inverseThreshold b e n : ℝ) ≤ bitGap obf poly ev ot n a
  let a n := if h : bad n then Classical.choose h else BitStages.idle (pub n+0) (ct n)
  have hit n (h : bad n) : (a n).work ≤ cap δ n ∧
      (inverseThreshold b e n : ℝ) ≤ bitGap obf poly ev ot n (a n) := by
    simpa only [a,dite_eq_left h] using Classical.choose_spec h
  have budget : Within (scale δ) (fun n => (a n).work) := by
    refine ⟨⟨10,1⟩,fun n => ?_⟩
    by_cases h : bad n
    · have hc : cap δ n ≤ scale δ n := by
        apply (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (Nat.le_ceil ((n:ℝ)^δ)))).trans
        rw [Real.rpow_natCast,show (2:ℝ)^⌈(n:ℝ)^δ⌉₊ = ((2^⌈(n:ℝ)^δ⌉₊:ℕ):ℝ) by norm_cast,Nat.floor_natCast]
        exact Nat.le_add_left _ _
      have bound := (hit n h).1.trans hc
      simp only [Monomial.eval,pow_one]
      omega
    · simp [a,dite_eq_right h,BitStages.idle_work,Monomial.eval]
  obtain ⟨m,hm⟩ := bit_ind_family obf poly ev ot a so ss sg perfect hδ hio hex budget b e hb
  refine ⟨m,fun n large legal attack gap => lt_of_not_ge fun work => ?_⟩
  exact (not_lt_of_ge (hit n ⟨attack,work,gap⟩).2) (hm n large legal)

end NuSeal.NativeWork
