import Theoretical.Transfer.ConstantSeededMenu
import Theoretical.Primitives.EncodedOTSupportMenuSource

set_option backward.isDefEq.respectTransparency false

/-! The internal seed does not alter the primitive's support language or the
receiver-security experiment. Source maps are tested only at the actual
internal-seed input; all primitive keys and challenge tapes stay unchanged. -/
noncomputable section
namespace NuSeal.Exploration.ConstantSeededMenu
open EncodedOracleDAG FiniteRealLaw EncodedOriginalQuantumPrograms EncodedOTSupportMenu

/-- Actual source completeness on the original k-bit key domain. -/
def MapComplete {r k cap M : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (reduce : NandArithmetic.Circuit (k+1) (matrixWidth M)) : Prop :=
  ∀ key, OTSupportReduction.Member (OTSupportReduction.supportInstance f key) →
    SourcePromise.Yes M (mappedMatrix reduce (appendBit key false))

/-- Actual source soundness on the original k-bit key domain. -/
def MapSound {r k cap M : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (reduce : NandArithmetic.Circuit (k+1) (matrixWidth M)) : Prop :=
  ∀ key, ¬ OTSupportReduction.Member (OTSupportReduction.supportInstance f key) →
    SourcePromise.No M (mappedMatrix reduce (appendBit key false))

/-- Classical and quantum compilation of the repaired DAG agree pointwise. -/
theorem compileC_law_eq_compileQ {count k : Nat}
    (inputWidth answerWidth : Fin count → Nat)
    (impl : EncodedClassicalOriginalMenu.Implementation inputWidth answerWidth)
    (reduce : ∀ i,NandArithmetic.Circuit (k+1) (inputWidth i)) (key : Bits k) :
    (compileC inputWidth answerWidth impl reduce).law key =
      (compileQ inputWidth answerWidth
        (EncodedClassicalOriginalMenu.toQuantum inputWidth answerWidth impl) reduce).law key := by
  rw [compileC_seed_law,compileQ_seed_law,EncodedClassicalOriginalMenu.compile_law_eq]

section Menu
variable {count r k cap : Nat} (size : Fin count → Nat) (hsize : ∀ i,16≤size i)
  (reduce : ∀ i,NandArithmetic.Circuit (k+1) (matrixWidth (size i)))
  (solve : ∀ i,QuantumOracleBackend.Primitive (matrixWidth (size i))
    (answerWidth (size i) (hsize i)+1))

def sourceRun (key : Bits k) : FiniteRealLaw (Fin count → Bool) :=
  freshRun (fun i => matrixWidth (size i)) (fun i => answerWidth (size i) (hsize i))
    solve reduce (appendBit key false)

/-- Exact all-coordinate acceptance laws use the original OT, including k=0. -/
theorem source_acceptance_laws {ST V : Type*}
    [Fintype ST] [Nonempty ST] [Fintype V]
    (ot : CircuitOT r k cap ST V) (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.toOT.SenderBound allowed rho) (hrho : rho<1)
    (hdecoder : ∀ choice receiver,allowed (ot.decode choice receiver))
    (tapeLaw : FiniteRealLaw (Bits r))
    (hsound : ∀ i,MapSound ot.firstCircuit (reduce i))
    (hno : ∀ i,SolverNo (hsize i) (solve i))
    (good : Fin count) (hcomplete : MapComplete ot.firstCircuit (reduce good))
    (hyes : SolverYes (hsize good) (solve good)) :
    (2/3 : ℝ)≤OTSupportReduction.menuAcceptance tapeLaw ot.toOT.first
      (sourceRun size hsize reduce solve) false ∧
    OTSupportReduction.menuAcceptance tapeLaw ot.toOT.first
      (sourceRun size hsize reduce solve) true=0 := by
  constructor
  · apply OTSupportReduction.menu_false_lower
    intro tape
    refine ⟨good,?_⟩
    change (freshRun _ _ solve reduce (appendBit (ot.toOT.first false tape) false)).prob _ ≥ _
    rw [freshRun_coordinate]
    have hh := hyes (decodeMatrix ((reduce good).eval (appendBit (ot.toOT.first false tape) false)))
      (hcomplete _ (OTSupportReduction.choice_zero_member ot.firstCircuit tape))
    simpa only [matrixBits_decodeMatrix] using hh
  · apply OTSupportReduction.menu_true_zero
    intro tape i
    change (freshRun _ _ solve reduce (appendBit (ot.toOT.first true tape) false)).prob _ = _
    rw [freshRun_coordinate]
    have hh := hno i (decodeMatrix ((reduce i).eval (appendBit (ot.toOT.first true tape) false)))
      (hsound i _ (OTSupportReduction.choice_one_not_member ot allowed rho
        hsecurity hrho hdecoder tape))
    simpa only [matrixBits_decodeMatrix] using hh

theorem source_constant_gap {ST V : Type*}
    [Fintype ST] [Nonempty ST] [Fintype V]
    (ot : CircuitOT r k cap ST V) (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.toOT.SenderBound allowed rho) (hrho : rho<1)
    (hdecoder : ∀ choice receiver,allowed (ot.decode choice receiver))
    (tapeLaw : FiniteRealLaw (Bits r))
    (hsound : ∀ i,MapSound ot.firstCircuit (reduce i))
    (hno : ∀ i,SolverNo (hsize i) (solve i))
    (good : Fin count) (hcomplete : MapComplete ot.firstCircuit (reduce good))
    (hyes : SolverYes (hsize good) (solve good)) :
    (2/3 : ℝ)≤|OTSupportReduction.menuGap tapeLaw ot.toOT.first
      (sourceRun size hsize reduce solve)| := by
  have h := source_acceptance_laws size hsize reduce solve ot allowed rho hsecurity hrho
    hdecoder tapeLaw hsound hno good hcomplete hyes
  unfold OTSupportReduction.menuGap
  rw [h.2,sub_zero]
  exact le_trans h.1 (le_abs_self _)

/-- Exact tested output of the actual repaired receiver. -/
theorem compileQ_source_acceptance (key : Bits k) :
    ((compileQ (fun i => matrixWidth (size i))
      (fun i => answerWidth (size i) (hsize i)) solve reduce).law key).testAcceptance
        (fun bits => bits 0) =
      (sourceRun size hsize reduce solve key).testAcceptance OTSupportReduction.menuOr := by
  rw [compileQ_seed_law,EncodedOTSupportMenu.compile_acceptance]
  rfl

/-- The receiver-security challenge still samples the original primitive keys. -/
theorem compileQ_source_experiment {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits k) (choice : Bool) :
    tapeLaw.expect (fun tape =>
      ((compileQ (fun i => matrixWidth (size i))
        (fun i => answerWidth (size i) (hsize i)) solve reduce).law
          (first choice tape)).testAcceptance (fun bits => bits 0)) =
      OTSupportReduction.menuAcceptance tapeLaw first
        (sourceRun size hsize reduce solve) choice := by
  rw [OTSupportReduction.menuAcceptance_eq_expect]
  exact tapeLaw.expect_congr fun tape => compileQ_source_acceptance size hsize reduce solve _

end Menu
end NuSeal.Exploration.ConstantSeededMenu

#print axioms NuSeal.Exploration.ConstantSeededMenu.source_acceptance_laws
#print axioms NuSeal.Exploration.ConstantSeededMenu.source_constant_gap

#print axioms NuSeal.Exploration.ConstantSeededMenu.compileC_law_eq_compileQ
#print axioms NuSeal.Exploration.ConstantSeededMenu.compileQ_source_experiment
