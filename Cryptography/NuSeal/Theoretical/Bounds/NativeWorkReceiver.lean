import Theoretical.Bounds.NativePaddingDegree
import Theoretical.Bounds.NativeWorkPrivacy
import Theoretical.Bounds.NativeWorkScale
import Theoretical.Source.SeededSourceInterfaceMenuResources

noncomputable section
namespace NuSeal.NativeWork
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedOTSupportMenu EncodedOriginalNativeRoles
open Exploration EncodedClassicalOriginalBackendBudget EncodedClassicalOriginalSecurityEnvelopes Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The singleton coordinate (advice fixed before the OT challenge) contains the
actual source solver and the original-key compiler with one internal seed wire. -/
def one {M k : ℕ} (hM : 16 ≤ M) (red : NandArithmetic.Circuit (k+1) (matrixWidth M))
    (solve : ClassicalOracleBackend.Primitive (matrixWidth M) (answerWidth M hM+1)) :=
  ConstantSeededMenu.compileC (fun _ : Fin 1 => matrixWidth M) (fun _ => answerWidth M hM)
    (fun _ => solve) (fun _ => red)

theorem one_cost (x y z : Monomial) : ∃ p : Monomial, ∀ {M k : ℕ} (hM : 16 ≤ M)
    (red : NandArithmetic.Circuit (k+1) (matrixWidth M))
    (solve : ClassicalOracleBackend.Primitive (matrixWidth M) (answerWidth M hM+1)) (n : ℕ),
    k ≤ x.eval n → red.gates ≤ y.eval n → solve.measuredResource ≤ z.eval n →
    (one hM red solve).measuredResource ≤ p.eval n := by
  obtain ⟨b,hb⟩ := compileBudget_polynomiallyBounded
  let raw := (((x.add y).add z).add (Monomial.const 1)).mul (Monomial.const 20)
  refine ⟨b.comp raw,fun {M k} hM red solve n hx hy hz => ?_⟩
  let inputs := fun _ : Fin 1 => matrixWidth M
  let answers := fun _ : Fin 1 => answerWidth M hM
  let impl : EncodedClassicalOriginalMenu.Implementation inputs answers := fun _ => solve
  let c := ConstantSeededMenu.receiver inputs answers (fun _ => red)
  have hprice : c.program.oracleCost (fun a => (impl a).measuredResource) = solve.measuredResource := by
    simp [c,impl]
  have hw := EncodedClassicalOriginalRecoveryResources.source_wires_le impl c.program
  have hconst : c.program.constants = 3 := by simp [c]
  have hgate : c.program.gates = red.gates+3 := by simp [c]
  have hcalls : c.program.calls = 1 := by simp [c]
  have hn : k+1+c.wires+QuantumOracleBackend.flatSteps c.program+
      c.program.oracleCost (fun a => (impl a).measuredResource) ≤ raw.eval n := by
    have a := x.eval_add y n
    have d := (x.add y).eval_add z n
    have e := ((x.add y).add z).eval_add (Monomial.const 1) n
    simp only [ClassicalOracleBackend.Primitive.measuredResource, QuantumOracleBackend.flatSteps,
      hconst,hgate,hcalls,raw,Monomial.eval_mul,Monomial.eval_const] at *
    omega
  exact (compiled_measuredResource_le_of_sum_le impl c _ hn).trans
    ((hb _).trans (b.eval_comp raw n))

theorem one_gap (ot : OTFamily) {lam M : ℕ} (hM : 16 ≤ M)
    (red : NandArithmetic.Circuit (ot.keyWidth lam+1) (matrixWidth M))
    (solve : ClassicalOracleBackend.Primitive (matrixWidth M) (answerWidth M hM+1))
    (complete : ConstantSeededMenu.MapComplete (ot.image lam).firstCircuit red)
    (sound : ConstantSeededMenu.MapSound (ot.image lam).firstCircuit red)
    (no : SolverNo hM (QuantumOracleBackend.fromClassical solve))
    (yes : SolverYes hM (QuantumOracleBackend.fromClassical solve))
    (allowed : (Bits (ot.responseWidth lam) → Bool) → Prop) (rho : ℝ)
    (hs : (ot.image lam).toOT.SenderBound allowed rho) (hr : rho < 1)
    (decode : ∀ b r, allowed ((ot.image lam).decode b r)) :
    (2/3 : ℝ) ≤ |(ot.receiverLaw lam false).kernelAcceptance (programTest (one hM red solve)) -
      (ot.receiverLaw lam true).kernelAcceptance (programTest (one hM red solve))| := by
  have h := ConstantSeededMenu.source_constant_gap (fun _ : Fin 1 => M) (fun _ => hM)
    (fun _ => red) (fun _ => QuantumOracleBackend.fromClassical solve) (ot.image lam) allowed rho hs hr decode
    (uniform (Bits (ot.receiverTape lam))) (fun _ => sound) (fun _ => no) 0 complete yes
  simp only [OTSupportReduction.menuGap,
    SeededSourceInterfaceMenuResources.source_acceptance_eq_classical_kernel, OTFamily.image_toOT] at h
  exact h

/-- Each actual high-advantage source index would give a bounded, constant-gap
test of native OT. All compiler costs and all primitive-law identifications are
part of the conclusion of the preceding finite lemmas. -/
theorem exclude (ot : OTFamily) {δ σ : ℝ} (hδ : 0 < δ) (security : OTPrivacy ot σ)
    {C d A j : ℕ} (hC : 0 < C) (hd : 1 ≤ d) (hex : (d:ℝ)*δ < σ)
    (maps : ∀ lam M, M ∈ NativeComplexity.band C d lam →
      ∃ r : NandArithmetic.Circuit (ot.keyWidth lam+1) (matrixWidth M),
      ConstantSeededMenu.MapComplete (ot.image lam).firstCircuit r ∧
      ConstantSeededMenu.MapSound (ot.image lam).firstCircuit r ∧ r.gates ≤ A*(lam+1)^j)
    (good : ℕ → Prop) (z : Monomial) (cutoff : ℕ)
    (solve : ∀ M (hM : 16 ≤ M), ClassicalOracleBackend.Primitive (matrixWidth M) (answerWidth M hM+1))
    (run : ∀ M (hM : 16 ≤ M), (solve M hM).measuredResource ≤ z.eval (scale δ M) ∧
      SolverNo hM (QuantumOracleBackend.fromClassical (solve M hM)) ∧
      (ActualRoleLegalIndex M → cutoff ≤ M → good M → SolverYes hM (QuantumOracleBackend.fromClassical (solve M hM)))) :
    ∃ start, ∀ M, start ≤ M → ActualRoleLegalIndex M → ¬ good M := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hσ : δ < σ := (le_mul_of_one_le_left hδ.le hd').trans_lt hex
  obtain ⟨key,hkey⟩ := ot.keyWidth_poly
  obtain ⟨p,hp⟩ := one_cost key ⟨A,j⟩ z
  obtain ⟨l,hl⟩ := eventually_atTop.mp (band_fit p hC hd hδ hex)
  obtain ⟨dec,hdec⟩ := EncodedClassicalOriginalNativeOTRoles.honestDecoder_native_admission ot
  obtain ⟨e,he⟩ := eventually_atTop.mp (local_fit dec hδ hσ)
  obtain ⟨s,hs⟩ := AsymptoticBudgets.eventually_le_inverse security.senderDecay 2 0 (by decide)
  obtain ⟨r,hr⟩ := AsymptoticBudgets.eventually_le_inverse security.receiverDecay 2 0 (by decide)
  obtain ⟨m,cover⟩ := NativeComplexity.covers_tail C d (max l (max e (max s r))) hC hd
  refine ⟨max m cutoff, fun M large legal high => ?_⟩
  obtain ⟨lam,law,far,band⟩ := cover M (by omega) legal.2
  obtain ⟨red,yesMap,noMap,hg⟩ := maps lam M band
  obtain ⟨hc,hn,hy⟩ := run M legal.1
  have hindex := (below_band hC hd band).trans (le_scale δ M)
  have ht := hp legal.1 red (solve M legal.1) (scale δ M) ((hkey lam).trans (key.eval_mono hindex))
    (hg.trans ((Monomial.mk A j).eval_mono hindex)) hc
  have ht' : PricedTest (cap σ lam) _ (programTest (one legal.1 red (solve M legal.1))) :=
    ⟨_,by simpa using ht.trans (hl lam (by omega) M band),fun _ => rfl⟩
  let allowed := fun test : Bits (ot.responseWidth lam) → Bool =>
    PricedTest (cap σ lam) _ (fun key => pure (test key))
  have ds := TwoMessageOT.SenderKernelBound.to_deterministic (ot.ot lam) _ _ (security.sender lam law)
  have smallS := hs lam (by omega)
  have smallR := hr lam (by omega)
  norm_num at smallS smallR
  have gap := one_gap ot legal.1 red (solve M legal.1) yesMap noMap hn (hy legal (by omega) high)
    allowed (security.senderGap lam) ds (by linarith) (fun b t => priced_of_allowed
      ((dec.eval_mono (le_scale δ lam)).trans (he lam (by omega))) (hdec lam b t))
  have upper := security.receiver lam law _ ht'
  linarith

end NuSeal.NativeWork
