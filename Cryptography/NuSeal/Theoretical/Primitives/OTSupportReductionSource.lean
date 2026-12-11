import Theoretical.Circuits.OTSupportReductionCircuit
import Theoretical.Source.SourcePromise
import Theoretical.Transfer.ParameterExecution

/-!
# The support reduction with the genuine original-source output check

Only the NP/PCP support-to-source gap map is an unconstructed algorithmic
obligation. Its data and elementary witness/NO certificates are exposed below.
There is no target-security, receiver-gap or source-hardness axiom. Given these
map certificates, primitive sender security and the source solver's promised
YES success imply the actual receiver's 2/3-versus-zero acceptance laws.
-/
namespace NuSeal.OTSupportReduction
open FiniteRealLaw GarblingCircuit RingEncoding

abbrev SourceMatrix (M : Nat) := Fin (M ^ 2) → Fin (M ^ 2) → Int

abbrev SourceOutput (M : Nat) (hM : 16 ≤ M) :=
  BinaryWord (SourceEncoding.bitLength (M ^ 2) 256 (generatedSourceParameters M hM).radius)

/-- Executable final check once the public original parameters are supplied.
It decodes a finite candidate and reconstructs the original (F*y,y,0) vector. -/
def checkWithParameters (M : Nat) (p : SourceParameters) (S : SourceMatrix M)
    (out : BinaryWord (SourceEncoding.bitLength (M ^ 2) 256 p.radius)) : Bool :=
  finalSourceCheck (z := p.width - 2 * M ^ 2) p S (SourceEncoding.decode p.radius out)

theorem checkWithParameters_cast (M : Nat) {p q : SourceParameters} (h : p = q)
    (S : SourceMatrix M)
    (out : BinaryWord (SourceEncoding.bitLength (M ^ 2) 256 q.radius)) :
    checkWithParameters M p S
      (cast (congrArg (fun p : SourceParameters =>
        BinaryWord (SourceEncoding.bitLength (M ^ 2) 256 p.radius)) h).symm out) =
      checkWithParameters M q S out := by
  subst q
  rfl

/-- Executable specialization to the unchanged generated parameters. The
parameter search is `ParameterExecution.sourceParameters`; its proved equality
with the mathematical selector is used only to cast the finite output type. -/
def originalCheck (M : Nat) (hM : 16 ≤ M) (S : SourceMatrix M)
    (out : SourceOutput M hM) : Bool :=
  checkWithParameters M (ParameterExecution.sourceParameters M) S
    (cast (congrArg (fun p : SourceParameters =>
      BinaryWord (SourceEncoding.bitLength (M ^ 2) 256 p.radius))
      (ParameterExecution.sourceParameters_eq M hM)).symm out)

@[simp] theorem originalCheck_eq (M : Nat) (hM : 16 ≤ M) (S : SourceMatrix M)
    (out : SourceOutput M hM) :
    originalCheck M hM S out = checkWithParameters M (generatedSourceParameters M hM) S out := by
  exact checkWithParameters_cast M (ParameterExecution.sourceParameters_eq M hM) S out

/-- Data of the missing NP-to-source map, with explicit witness transport.
No semantic/security assertion is a field. -/
structure SourceMapData (r k cap M : Nat) where
  matrix : Instance r k cap → SourceMatrix M
  witness : Instance r k cap → Bits r → Fin (M ^ 2) → Int

/-- Elementary YES certificates for the proposed map. These obligations can
be discharged by an actual NP/PCP map plus its source padding construction. -/
def SourceMapData.Complete {r k cap M : Nat} (map : SourceMapData r k cap M) : Prop :=
  ∀ x tape, verify x tape = true →
    SourcePromise.BinaryVector (map.witness x tape) ∧
      (∀ j, rowEval (map.matrix x) (map.witness x tape) j = 1) ∧
      coeffNormSq (map.witness x tape) = (M / 16 : Nat)

/-- The gap map's NO certificate is an integer lower norm bound for every
solution of its rows. It does not mention an OT advantage or any solver. -/
def SourceMapData.Sound {r k cap M : Nat} (map : SourceMapData r k cap M) : Prop :=
  ∀ x, ¬ Member x → ∀ c : Fin (M ^ 2) → Int,
    (∀ j, rowEval (map.matrix x) c j = 1) → (M : Int) ≤ coeffNormSq c

def SourceMapData.Binary {r k cap M : Nat} (map : SourceMapData r k cap M) : Prop :=
  ∀ x, BinaryMatrix (map.matrix x)

def SourceMapData.reduce {r k cap M : Nat} (map : SourceMapData r k cap M)
    (f : Bounded (1 + r) k cap) : Bits k → SourceMatrix M :=
  fun key => map.matrix (supportInstance f key)

theorem SourceMapData.yes_of_member {r k cap M : Nat} (map : SourceMapData r k cap M)
    (hcomplete : map.Complete) (x : Instance r k cap) (hx : Member x) :
    SourcePromise.Yes M (map.matrix x) := by
  obtain ⟨tape, htape⟩ := hx
  exact ⟨map.witness x tape, hcomplete x tape htape⟩

theorem SourceMapData.no_of_not_member {r k cap M : Nat} (map : SourceMapData r k cap M)
    (hsound : map.Sound) (x : Instance r k cap) (hx : ¬ Member x) :
    SourcePromise.No M (map.matrix x) := hsound x hx

theorem originalCheck_no (M : Nat) (hM : 16 ≤ M) (S : SourceMatrix M)
    (hS : BinaryMatrix S) (hno : SourcePromise.No M S) (out : SourceOutput M hM) :
    originalCheck M hM S out = false := by
  rw [originalCheck_eq]
  exact SourcePromise.generated_no_finalSourceCheck M hM (by decide) S hno
    (by omega) hS _

/-- A promised source search solver's exact success obligation. It is allowed
arbitrary finite real output weights (including quantum classical-output laws). -/
def SolverYes (M : Nat) (hM : 16 ≤ M)
    (solve : SourceMatrix M → FiniteRealLaw (SourceOutput M hM)) : Prop :=
  ∀ S, BinaryMatrix S → SourcePromise.Yes M S →
    (2 / 3 : ℝ) ≤ (solve S).testAcceptance (originalCheck M hM S)

theorem source_choice_zero_accepts {r k cap M : Nat} (hM : 16 ≤ M)
    (f : Bounded (1 + r) k cap) (tapeLaw : FiniteRealLaw (Bits r))
    (map : SourceMapData r k cap M)
    (hcomplete : map.Complete) (hbinary : map.Binary)
    (solve : SourceMatrix M → FiniteRealLaw (SourceOutput M hM))
    (hsolver : SolverYes M hM solve) :
    (2 / 3 : ℝ) ≤ acceptance tapeLaw (first f) (map.reduce f) solve (originalCheck M hM) false := by
  apply acceptance_false_lower tapeLaw (first f) (map.reduce f) solve
    (originalCheck M hM) (fun S => BinaryMatrix S ∧ SourcePromise.Yes M S) (2 / 3)
  · intro tape
    exact ⟨hbinary _, map.yes_of_member hcomplete _ (choice_zero_member f tape)⟩
  · intro S hS
    exact hsolver S hS.1 hS.2

theorem source_choice_one_accepts_zero {r k cap M : Nat} {ST V : Type*}
    [Fintype ST] [Nonempty ST] [Fintype V]
    (hM : 16 ≤ M) (ot : CircuitOT r k cap ST V)
    (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.toOT.SenderBound allowed rho) (hrho : rho < 1)
    (hdecoder : ∀ choice receiver, allowed (ot.decode choice receiver))
    (tapeLaw : FiniteRealLaw (Bits r)) (map : SourceMapData r k cap M)
    (hsound : map.Sound) (hbinary : map.Binary)
    (solve : SourceMatrix M → FiniteRealLaw (SourceOutput M hM)) :
    acceptance tapeLaw ot.toOT.first (map.reduce ot.firstCircuit) solve (originalCheck M hM) true = 0 := by
  apply acceptance_true_zero tapeLaw ot.toOT.first (map.reduce ot.firstCircuit) solve
    (originalCheck M hM) (fun S => BinaryMatrix S ∧ SourcePromise.No M S)
  · intro tape
    exact ⟨hbinary _, map.no_of_not_member hsound _
      (choice_one_not_member ot allowed rho hsecurity hrho hdecoder tape)⟩
  · intro S hS out
    exact originalCheck_no M hM S hS.1 hS.2 out

/-- §10.2's constant gap is derived from the source solver and original check.
The map certificates remain transparent, and resource/security applicability
must still be established for this actual receiver program. -/
theorem source_receiver_constant_gap {r k cap M : Nat} {ST V : Type*}
    [Fintype ST] [Nonempty ST] [Fintype V]
    (hM : 16 ≤ M) (ot : CircuitOT r k cap ST V)
    (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.toOT.SenderBound allowed rho) (hrho : rho < 1)
    (hdecoder : ∀ choice receiver, allowed (ot.decode choice receiver))
    (tapeLaw : FiniteRealLaw (Bits r)) (map : SourceMapData r k cap M)
    (hcomplete : map.Complete) (hsound : map.Sound) (hbinary : map.Binary)
    (solve : SourceMatrix M → FiniteRealLaw (SourceOutput M hM))
    (hsolver : SolverYes M hM solve) :
    (2 / 3 : ℝ) ≤ |receiverGap tapeLaw ot.toOT.first (map.reduce ot.firstCircuit)
      solve (originalCheck M hM)| := by
  have hlo := source_choice_zero_accepts hM ot.firstCircuit tapeLaw map hcomplete hbinary solve hsolver
  have hzero := source_choice_one_accepts_zero hM ot allowed rho hsecurity hrho hdecoder
    tapeLaw map hsound hbinary solve
  unfold receiverGap
  rw [hzero, sub_zero]
  exact le_trans hlo (le_abs_self _)

end NuSeal.OTSupportReduction
