import Theoretical.Primitives.EncodedKEEncryptionBatch
import Theoretical.Transfer.Encoded.EncodedCommonOracleEmbedding

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Literal nonuniform advice is physical constant syntax. Every advice bit
has one charged constant site, independently of its value. -/
namespace NuSeal.EncodedKEHybrid
open EncodedOracleDAG FiniteRealLaw

def literal {σ : Signature} (n : Nat) (b : Bool) : Circuit σ n 1 :=
  ⟨n+1, .const (.inputs n) b, fun _ => Fin.last n⟩

@[simp] theorem literal_eval {σ : Signature} (sem : Semantics σ) (n : Nat)
    (b : Bool) (x : Bits n) : (literal n b).eval sem x = FiniteRealLaw.pure (fun _ => b) := by
  simp only [literal, Circuit.eval, Program.eval, law_map_pure]
  simp only [appendBit_new]

def advice {σ : Signature} (n : Nat) {width : Nat} (bits : Bits width) : Circuit σ n width :=
  (Circuit.bundleCount (fun i => literal n (bits i))).mapOutput
    (fun i => finProdFinEquiv (i, (0 : Fin 1)))

theorem ordered_pure {A : Type} [Fintype A] {n : Nat} (xs : Fin n → A) :
    ordered (fun i => FiniteRealLaw.pure (xs i)) = FiniteRealLaw.pure xs := by
  induction n with
  | zero =>
    have h : (Fin.elim0 : Fin 0 → A) = xs := funext fun i => Fin.elim0 i
    simp [ordered, h]
  | succ n ih =>
    simp only [ordered, FiniteRealLaw.pure_bind, ih, law_map_pure]
    congr 1
    exact Fin.cons_self_tail xs

@[simp] theorem advice_eval {σ : Signature} (sem : Semantics σ) (n : Nat)
    {width : Nat} (bits : Bits width) (x : Bits n) :
    (advice n bits).eval sem x = FiniteRealLaw.pure bits := by
  rw [advice, Circuit.eval_mapOutput, Circuit.eval_bundleCount_ordered]
  simp only [literal_eval, ordered_pure, law_map_pure]
  congr 1
  funext i
  simp []

@[simp] theorem advice_constants {σ : Signature} (n : Nat) {width : Nat} (bits : Bits width) :
    (advice (σ := σ) n bits).program.constants = width := by
  simp [advice, Circuit.mapOutput, literal, Program.constants]
@[simp] theorem advice_gates {σ : Signature} (n : Nat) {width : Nat} (bits : Bits width) :
    (advice (σ := σ) n bits).program.gates = 0 := by
  simp [advice, Circuit.mapOutput, literal, Program.gates]
@[simp] theorem advice_calls {σ : Signature} (n : Nat) {width : Nat} (bits : Bits width) :
    (advice (σ := σ) n bits).program.calls = 0 := by
  simp [advice, Circuit.mapOutput, literal, Program.calls]
@[simp] theorem advice_oracleCost {σ : Signature} (n : Nat) {width : Nat}
    (bits : Bits width) (price : σ.Op → Nat) :
    (advice (σ := σ) n bits).program.oracleCost price = 0 := by
  simp [advice, Circuit.mapOutput, literal, Program.oracleCost]

end NuSeal.EncodedKEHybrid
