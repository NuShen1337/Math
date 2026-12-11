import Theoretical.Compiler.CompilerSignedPayloadSelect
import Theoretical.Compiler.CompilerSignedPayloadWord

/-! # Rank-selected canonical signed coefficients as actual NAND syntax -/
namespace NuSeal.CompilerSignedPayload
open NandArithmetic CompilerTagCircuit CompilerMixing

/-- Select the sign and the full coefficient at the very same sorted position,
then conditionally negate and canonicalize that coefficient. -/
def signedSelectCircuit {m n w : Nat} (seed : Fin m) (rank : Circuit m n)
    (signs : Fin n → Fin m) (payload : Fin n → Fin (w+1) → Fin m) : Circuit m (w+1) :=
  ((selectBit seed rank signs).fanout (selectWord seed rank payload)).comp (signedWordCircuit w)

theorem signedSelectCircuit_eval {m n w : Nat} (seed : Fin m) (rank : Circuit m n)
    (signs : Fin n → Fin m) (payload : Fin n → Fin (w+1) → Fin m)
    (x : Fin m → Bool) (k : Fin n) (hr : wordValue (rank.eval x) = k.val) :
    (signedSelectCircuit seed rank signs payload).eval x =
      signedWord (x (signs k)) (x ∘ payload k) := by
  have hs : (selectBit seed rank signs).eval x = fun _ : Fin 1 => x (signs k) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, selectBit_eval seed rank signs x k hr]
  simp only [signedSelectCircuit, Circuit.eval_comp, Circuit.eval_fanout, hs,
    selectWord_eval seed rank payload x k hr]
  exact signedWordCircuit_eval w _ _

/-- The full payload word is the original coefficient encoder applied to the
actual signed inverse-permutation coordinate, on every raw input. -/
theorem signedSelectCircuit_encode {m n w : Nat} (seed : Fin m) (rank : Circuit m n)
    (signs : Fin n → Fin m) (payload : Fin n → Fin (w+1) → Fin m)
    (x : Fin m → Bool) (k : Fin n) (hr : wordValue (rank.eval x) = k.val) :
    (signedSelectCircuit seed rank signs payload).eval x = fun b =>
      SourceEncoding.bitToBool (SourceEncoding.encodeCoefficient w
        (signAction (x (signs k)) (decodeWord (x ∘ payload k))) b) := by
  rw [signedSelectCircuit_eval seed rank signs payload x k hr, signedWord_eq_encode]

/-- All selector copies and all signed-word gates are charged. -/
def signedSelectGateBound (n t w : Nat) : Nat :=
  (w+2) * (n * (2 * CompilerTagCircuit.gateBound n t + 40 * n + 7) + 4) + (3*w+10)

@[simp] theorem signedSelectCircuit_gates {m n w : Nat} (seed : Fin m) (rank : Circuit m n)
    (signs : Fin n → Fin m) (payload : Fin n → Fin (w+1) → Fin m) :
    (signedSelectCircuit seed rank signs payload).gates =
      (w+2) * (n * (2 * rank.gates + 40 * n + 7) + 4) + (3*w+10) := by
  simp [signedSelectCircuit]
  ring

def inverseCoefficientCircuit {m n t w : Nat} (seed : Fin m)
    (tags : Fin n → Fin t → Fin m) (signs : Fin n → Fin m)
    (payload : Fin n → Fin (w+1) → Fin m) (i : Fin n) : Circuit m (w+1) :=
  signedSelectCircuit seed (rankCircuit seed tags i) signs payload

theorem inverseCoefficientCircuit_eval {m n t w : Nat} (seed : Fin m)
    (tags : Fin n → Fin t → Fin m) (signs : Fin n → Fin m)
    (payload : Fin n → Fin (w+1) → Fin m) (i : Fin n) (x : Fin m → Bool) :
    (inverseCoefficientCircuit seed tags signs payload i).eval x =
      signedWord (x (signs ((Compiler.tagPermutation (fun j => wordValue (x ∘ tags j))).symm i)))
        (x ∘ payload ((Compiler.tagPermutation (fun j => wordValue (x ∘ tags j))).symm i)) := by
  exact signedSelectCircuit_eval seed _ signs payload x _ (rankCircuit_inverse seed tags i x)

theorem inverseCoefficientCircuit_gates_le {m n t w : Nat} (seed : Fin m)
    (tags : Fin n → Fin t → Fin m) (signs : Fin n → Fin m)
    (payload : Fin n → Fin (w+1) → Fin m) (i : Fin n) :
    (inverseCoefficientCircuit seed tags signs payload i).gates ≤ signedSelectGateBound n t w := by
  rw [inverseCoefficientCircuit, signedSelectCircuit_gates]
  have hr := rankCircuit_gates_le seed tags i
  unfold signedSelectGateBound
  gcongr

end NuSeal.CompilerSignedPayload
