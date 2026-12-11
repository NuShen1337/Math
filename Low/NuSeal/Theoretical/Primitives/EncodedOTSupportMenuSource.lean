import Theoretical.Primitives.EncodedOTSupportMenu
import Theoretical.Recovery.EncodedOriginalRecoveryComplete

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Original-source instantiation of the finite menu receiver. The only
external reduction hypotheses are decision-preserving YES/NO assertions for
the supplied NAND matrix maps. The source matrix is ordinary runtime input.
The concrete recovery compiler's flag is justified by its original checker,
including on NO inputs and on every unsuccessful trial outcome. -/
noncomputable section
namespace NuSeal.EncodedOTSupportMenu
open EncodedOracleDAG FiniteRealLaw EncodedOriginalQuantumPrograms

noncomputable local instance extraFintype {s a m N : Nat}
    {g : Compiler.EvaluatorGraph s a m} : Fintype (InnerMatrixScheme.Generated.Extra g N) :=
  inferInstance

abbrev matrixWidth (M : Nat) := M^2*M^2
abbrev answerWidth (M : Nat) (hM : 16≤M) := SourcePaddingCircuit.originalLength M hM

def decodeMatrix {M : Nat} (bits : Bits (matrixWidth M)) :
    SourcePaddingCircuit.originalInstance M :=
  fun j i => bits (finProdFinEquiv (j,i))

@[simp] theorem matrixBits_decodeMatrix {M : Nat} (bits : Bits (matrixWidth M)) :
    EncodedOriginalRecoveryTrials.matrixBits (decodeMatrix bits) = bits := by
  funext ji
  change bits (finProdFinEquiv (finProdFinEquiv.symm ji)) = bits ji
  rw [Equiv.apply_symm_apply]

@[simp] theorem decodeMatrix_matrixBits {M : Nat} (a : SourcePaddingCircuit.originalInstance M) :
    decodeMatrix (EncodedOriginalRecoveryTrials.matrixBits a) = a := by
  funext j i
  simp [EncodedOriginalRecoveryTrials.matrixBits, decodeMatrix]

/-- Only matrix bits are executed. No choice of a YES witness is an input. -/
def mappedMatrix {M keyWidth : Nat} (reduce : NandArithmetic.Circuit keyWidth (matrixWidth M))
    (key : Bits keyWidth) : OTSupportReduction.SourceMatrix M :=
  SourcePaddingCircuit.matrix (decodeMatrix (reduce.eval key))

theorem mappedMatrix_binary {M keyWidth : Nat}
    (reduce : NandArithmetic.Circuit keyWidth (matrixWidth M)) (key : Bits keyWidth) :
    BinaryMatrix (mappedMatrix reduce key) := SourcePaddingCircuit.matrix_binary _

/-- Transparent external Karp completeness, for the actual public first code. -/
def MapComplete {r k cap M : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (reduce : NandArithmetic.Circuit k (matrixWidth M)) : Prop :=
  ∀ key, OTSupportReduction.Member (OTSupportReduction.supportInstance f key) →
    SourcePromise.Yes M (mappedMatrix reduce key)

/-- Transparent external integer gap preservation; no receiver advantage. -/
def MapSound {r k cap M : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (reduce : NandArithmetic.Circuit k (matrixWidth M)) : Prop :=
  ∀ key, ¬ OTSupportReduction.Member (OTSupportReduction.supportInstance f key) →
    SourcePromise.No M (mappedMatrix reduce key)

/-- An external matrix-only Karp map can instantiate the executable interface
by proving what its supplied NAND graph computes. No witness-generation map
is required or executed. -/
theorem decisionMap_interface {r k cap M : Nat}
    (f : GarblingCircuit.Bounded (1+r) k cap)
    (matrix : OTSupportReduction.Instance r k cap → OTSupportReduction.SourceMatrix M)
    (reduce : NandArithmetic.Circuit k (matrixWidth M))
    (hcompute : ∀ key, mappedMatrix reduce key =
      matrix (OTSupportReduction.supportInstance f key))
    (hyes : ∀ x, OTSupportReduction.Member x → SourcePromise.Yes M (matrix x))
    (hno : ∀ x, ¬ OTSupportReduction.Member x → SourcePromise.No M (matrix x)) :
    MapComplete f reduce ∧ MapSound f reduce := by
  constructor
  · intro key hk
    rw [hcompute]
    exact hyes _ hk
  · intro key hk
    rw [hcompute]
    exact hno _ hk

def SolverYes {M : Nat} (hM : 16≤M)
    (solve : QuantumOracleBackend.Primitive (matrixWidth M) (answerWidth M hM+1)) : Prop :=
  ∀ a : SourcePaddingCircuit.originalInstance M,
    SourcePromise.Yes M (SourcePaddingCircuit.matrix a) →
    (2/3 : ℝ) ≤ (solve.law (EncodedOriginalRecoveryTrials.matrixBits a)).testAcceptance flag

def SolverNo {M : Nat} (hM : 16≤M)
    (solve : QuantumOracleBackend.Primitive (matrixWidth M) (answerWidth M hM+1)) : Prop :=
  ∀ a : SourcePaddingCircuit.originalInstance M,
    SourcePromise.No M (SourcePaddingCircuit.matrix a) →
    (solve.law (EncodedOriginalRecoveryTrials.matrixBits a)).testAcceptance flag = 0

@[simp] theorem readAnswer_isSome {M : Nat} (hM : 16≤M)
    (packet : Bits (answerWidth M hM+1)) :
    (EncodedOriginalRecoveryComplete.readAnswer hM packet).isSome = flag packet := by
  simp only [EncodedOriginalRecoveryComplete.readAnswer, Option.isSome_map,
    FinalRecoveryCircuit.packetDecode, FinalRecoveryCircuit.present, flag]
  split <;> simp_all

/-- The existential YES certificate needed by original recovery is obtained
inside the proof; it is never supplied to the executed menu or solver. -/
theorem sourcePromise_yes_originalVerify {M : Nat} (hM : 16≤M)
    (a : SourcePaddingCircuit.originalInstance M)
    (hyes : SourcePromise.Yes M (SourcePaddingCircuit.matrix a)) :
    ∃ w, SourcePaddingCircuit.originalVerify M hM a w = true :=
  SourcePromise.generated_yes_sourceVerifier M hM (d := 256) (by decide)
    (SourcePaddingCircuit.matrix a) hyes

/-- Direct adapter for the actual original-recovery success theorem's event.
It requires only a source theorem on original YES inputs, with no new target
security claim, guessed advantage, or executable witness transport. -/
theorem solverYes_of_original_success {M : Nat} (hM : 16≤M)
    (solve : QuantumOracleBackend.Primitive (matrixWidth M) (answerWidth M hM+1))
    (hsuccess : ∀ a : SourcePaddingCircuit.originalInstance M,
      (∃ w, SourcePaddingCircuit.originalVerify M hM a w = true) →
      (2/3 : ℝ) < (solve.law (EncodedOriginalRecoveryTrials.matrixBits a)).prob
        (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hM packet).isSome = true)) :
    SolverYes hM solve := by
  intro a hyes
  have h := hsuccess a (sourcePromise_yes_originalVerify hM a hyes)
  exact le_of_lt (by simpa only [readAnswer_isSome, testAcceptance] using h)

/-- The concrete recovery flag has the exact first-checked-answer event law. -/
theorem recovery_flag_probability {M : Nat} (hM : 16≤M) {s m : Nat}
    (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength M hM) m)
    {r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    (p : Programs g M r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
    (source : EncodedOriginalRecoverySource.SourcePrimitive hM (s := s))
    (hcorrect : p.outer.Correct) {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (a0 : ℚ) (ha : 0<a0) (R : Nat)
    (a : SourcePaddingCircuit.originalInstance M) :
    ((EncodedOriginalRecoveryComplete.compile hM g p source imageOT a0 ha R).law
      (EncodedOriginalRecoveryTrials.matrixBits a)).testAcceptance flag =
    ((EncodedOriginalRecoveryTrials.law hM g p source hcorrect imageOT a0 ha a).iid R).prob
      (fun trials => (FinalSourceMatrixTM2.returnedOriginal hM g a trials).isSome = true) := by
  have h := EncodedOriginalRecoveryComplete.compile_returned_law hM g p source hcorrect
    imageOT a0 ha R a (fun out => out.isSome = true)
  simpa only [readAnswer_isSome, testAcceptance] using h

/-- NO soundness is derived from the actual raw-matrix check in the compiled
recovery program, not assumed for an arbitrary presence-bit primitive. -/
theorem recovery_solverNo {M : Nat} (hM : 16≤M) {s m : Nat}
    (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength M hM) m)
    {r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    (p : Programs g M r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
    (source : EncodedOriginalRecoverySource.SourcePrimitive hM (s := s))
    (hcorrect : p.outer.Correct) {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (a0 : ℚ) (ha : 0<a0) (R : Nat) :
    SolverNo hM (EncodedOriginalRecoveryComplete.compile hM g p source imageOT a0 ha R) := by
  intro a hno
  rw [recovery_flag_probability hM g p source hcorrect imageOT a0 ha R a]
  have hz : ∀ w, FiniteMain.verifyAnswer hM a w = false := by
    intro w
    exact SourcePromise.generated_no_finalSourceCheck M hM (by decide)
      (SourcePaddingCircuit.matrix a) hno (by omega) (SourcePaddingCircuit.matrix_binary a) w
  have hnone : ∀ trials : Fin R → EncodedOriginalRecoveryTrials.Trial
      (keyWidth := keyWidth) hM g,
      FinalSourceMatrixTM2.returnedOriginal hM g a trials = none := by
    intro trials
    rw [FinalSourceMatrixTM2.returnedOriginal_eq]
    exact FiniteMain.sourceResult_no_false_positive hM g a hz trials
  simp only [hnone, Option.isSome_none, Bool.false_eq_true]
  simp [FiniteRealLaw.prob, FiniteRealLaw.expect, FiniteRealLaw.indicator]

section SourceMenu
variable {count r k cap : Nat} (size : Fin count → Nat) (hsize : ∀ i, 16≤size i)
  (reduce : ∀ i, NandArithmetic.Circuit k (matrixWidth (size i)))
  (solve : ∀ i, QuantumOracleBackend.Primitive (matrixWidth (size i))
    (answerWidth (size i) (hsize i)+1))

theorem freshRun_coordinate (key : Bits k) (i : Fin count) :
    (freshRun (fun j => matrixWidth (size j)) (fun j => answerWidth (size j) (hsize j))
      solve reduce key).prob (fun bits => bits i = true) =
    ((solve i).law ((reduce i).eval key)).testAcceptance flag :=
  OTSupportReduction.freshMenuRun_coordinate _ _ _ i

/-- The actual compiled menu's semantic experiment has a constant gap whenever
one included source size is good. All sizes must reject mapped NO instances. -/
theorem source_menu_acceptance_laws {ST V : Type*}
    [Fintype ST] [Nonempty ST] [Fintype V]
    (ot : CircuitOT r k cap ST V) (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.toOT.SenderBound allowed rho) (hrho : rho < 1)
    (hdecoder : ∀ choice receiver, allowed (ot.decode choice receiver))
    (tapeLaw : FiniteRealLaw (Bits r))
    (hsound : ∀ i, MapSound ot.firstCircuit (reduce i))
    (hno : ∀ i, SolverNo (hsize i) (solve i))
    (good : Fin count) (hcomplete : MapComplete ot.firstCircuit (reduce good))
    (hyes : SolverYes (hsize good) (solve good)) :
    let run := freshRun (fun j => matrixWidth (size j))
      (fun j => answerWidth (size j) (hsize j)) solve reduce
    (2/3 : ℝ) ≤ OTSupportReduction.menuAcceptance tapeLaw ot.toOT.first run false ∧
      OTSupportReduction.menuAcceptance tapeLaw ot.toOT.first run true = 0 := by
  dsimp only
  constructor
  · apply OTSupportReduction.menu_false_lower
    intro tape
    refine ⟨good, ?_⟩
    rw [freshRun_coordinate]
    have hh := hyes (decodeMatrix ((reduce good).eval (ot.toOT.first false tape)))
      (hcomplete _ (OTSupportReduction.choice_zero_member ot.firstCircuit tape))
    simpa only [matrixBits_decodeMatrix] using hh
  · apply OTSupportReduction.menu_true_zero
    intro tape i
    rw [freshRun_coordinate]
    have hh := hno i (decodeMatrix ((reduce i).eval (ot.toOT.first true tape)))
      (hsound i _ (OTSupportReduction.choice_one_not_member ot allowed rho
        hsecurity hrho hdecoder tape))
    simpa only [matrixBits_decodeMatrix] using hh

theorem source_menu_constant_gap {ST V : Type*}
    [Fintype ST] [Nonempty ST] [Fintype V]
    (ot : CircuitOT r k cap ST V) (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.toOT.SenderBound allowed rho) (hrho : rho < 1)
    (hdecoder : ∀ choice receiver, allowed (ot.decode choice receiver))
    (tapeLaw : FiniteRealLaw (Bits r))
    (hsound : ∀ i, MapSound ot.firstCircuit (reduce i))
    (hno : ∀ i, SolverNo (hsize i) (solve i))
    (good : Fin count) (hcomplete : MapComplete ot.firstCircuit (reduce good))
    (hyes : SolverYes (hsize good) (solve good)) :
    (2/3 : ℝ) ≤ |OTSupportReduction.menuGap tapeLaw ot.toOT.first
      (freshRun (fun j => matrixWidth (size j))
        (fun j => answerWidth (size j) (hsize j)) solve reduce)| := by
  have h := source_menu_acceptance_laws size hsize reduce solve ot allowed rho
    hsecurity hrho hdecoder tapeLaw hsound hno good hcomplete hyes
  unfold OTSupportReduction.menuGap
  rw [h.2, sub_zero]
  exact le_trans h.1 (le_abs_self _)
end SourceMenu

end NuSeal.EncodedOTSupportMenu

#print axioms NuSeal.EncodedOTSupportMenu.decisionMap_interface
#print axioms NuSeal.EncodedOTSupportMenu.recovery_flag_probability
#print axioms NuSeal.EncodedOTSupportMenu.recovery_solverNo
#print axioms NuSeal.EncodedOTSupportMenu.source_menu_acceptance_laws
#print axioms NuSeal.EncodedOTSupportMenu.source_menu_constant_gap
