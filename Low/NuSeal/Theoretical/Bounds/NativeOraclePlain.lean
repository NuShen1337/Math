import Theoretical.Bounds.NativeOracleRun

/-! The oracle-free specialization embeds ordinary transition tables into
any signature, including the native CCA2 interface. -/
noncomputable section
namespace NuSeal.SequentialOracleTM

open Complexity Complexity.CircuitUnrolling EncodedOracleDAG NativeWork FiniteRealLaw
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ} (tm : TM k)
local notation "m" => tm.toOracleTM
local notation "M" => localMachine m

private def plainStep {σ : Signature} (T : ℕ) : Circuit σ (configWidth M T) (configWidth M T) :=
  (⟨(configWidth M T)+1, .const (.inputs (configWidth M T)) false, id⟩ : Circuit σ (configWidth M T) ((configWidth M T)+1)).comp
    (Circuit.ofNand (localNand M T))

def plainStage {σ : Signature} (n output ticks : ℕ) :
    ClockedOracleStage σ n output where
  tapeWidth := configWidth M (horizon ticks output)
  setup := setup m (horizon ticks output) n
  transition := plainStep tm (horizon ticks output)
  read := (stage m n output ticks).read
  ticks := ticks

theorem plainStep_observe {σ : Signature} (sem : Semantics σ) (T : ℕ)
    (c : OracleCfg k (m).Q) (h : HeadsLt T (asCfg m c))
    (test : Bits (configWidth M T) → List (Event σ) → ℝ) :
    observeCircuit sem (plainStep tm T) (encode m T c) test =
      test (encode m T (next m (fun _ => false) c)) [] := by
  rw [plainStep, observeCircuit_comp]
  have hpre (f : Bits ((configWidth M T)+1) → List (Event σ) → ℝ) :
      observeCircuit sem (⟨(configWidth M T)+1, .const (.inputs (configWidth M T)) false, id⟩ :
        Circuit σ (configWidth M T) ((configWidth M T)+1)) (encode m T c) f =
        f (appendBit (encode m T c) false) [] := by
    simp only [observeCircuit, Program.observe_const, Program.observe_inputs, Function.comp_id]
  rw [hpre, observe_ofNand]
  simp only [List.nil_append]
  rw [← append_single]
  have hlocal := localNand_eval M T (asCfg m c) h false
  rw [local_next m (fun _ => false) c false (by simp [isQuery])] at hlocal
  exact congrArg (fun y => test y []) hlocal

theorem plain_compile_observe {σ : Signature} (sem : Semantics σ) {n output ticks : ℕ}
    (x : Bits n) (test : Bits output → List (Event σ) → ℝ) :
    observeCircuit sem (plainStage (σ := σ) tm n output ticks).compile x test =
      test (outputBits m (run m (fun _ => false) ((m).initCfg (List.ofFn x)) ticks) output) [] := by
  let T := horizon ticks output
  let s := plainStage (σ := σ) tm n output ticks
  let c := (m).initCfg (List.ofFn x)
  have h (i : ℕ) (hi : i ≤ ticks)
      (f : Bits (configWidth M T) → List (Event σ) → ℝ) :
      s.observeSteps sem i (encode m T c) f =
        f (encode m T (run m (fun _ => false) c i)) [] := by
    have hs : ∀ j < i, HeadsLt T (asCfg m (run m (fun _ => false) c j)) := by
      intro j hj tape
      have hc : (tape.get (asCfg m (run m (fun _ => false) c j))).head ≤ j :=
        heads_run m (fun _ => false) (List.ofFn x) j tape
      change _ < ticks+output+1
      omega
    have hf := observeSteps_simulation s sem id
      (fun j => encode m T (run m (fun _ => false) c j))
      (fun _ => []) (fun _ => []) rfl (fun _ => rfl) i (by
        intro j hj test'
        simp only [List.map_id]
        exact plainStep_observe tm sem T _ (hs j hj) test') f
    simpa only [List.map_id, run] using hf
  change observeCircuit sem s.compile x test = _
  unfold observeCircuit
  rw [ClockedOracleStage.compile_observe s sem x test]
  change observeCircuit sem (setup m T n) x _ = _
  rw [setup_observe]
  simp only [List.nil_append]
  rw [show s.ticks = ticks from rfl, h ticks (le_refl _)]
  congr 1
  funext i
  change encode m T _ (atomWire m T _) = _
  rw [atomWire,encode_atom]
  rfl

theorem plain_charge_le {σ : Signature} (n output ticks : ℕ) :
    (plainStage (σ := σ) tm n output ticks).charge ≤
      chargeCoefficient m * (ticks+output+3)^2 := by
  let T := horizon ticks output
  have hsites : sites (plainStep (σ := σ) tm T) = 1+(localNand M T).gates := by
    rw [plainStep,sites_comp,sites_ofNand]
    rfl
  have hwidth := configWidth_le M T
  have hsetup' := setup_sites (σ := σ) m T n
  let R := T+2
  let A := widthCoefficient m
  have hlocal : (localNand M T).gates ≤ 4*stepSizeCoeff M*R^2 := localNand_gates M T
  have hR : R ≤ R^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by dsimp [R]; omega)
  have hw : configWidth M T ≤ A*R^2 := hwidth.trans (Nat.mul_le_mul_left A hR)
  have hw' := Nat.mul_le_mul_left 4 hw
  have hclock : ticks ≤ R^2 := by
    apply Nat.le_trans _ hR
    dsimp [R,T,horizon]
    omega
  have htwo : 2 ≤ 2*R^2 := by
    have hpos : 1 ≤ R := by dsimp [R]; omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 (hpos.trans hR)
  have he :
      (5*A+4*stepSizeCoeff M+3)*R^2 = A*R^2+4*(A*R^2)+4*stepSizeCoeff M*R^2+2*R^2+R^2 := by ring
  change configWidth M T + sites (setup m T n) + sites (plainStep tm T) + ticks ≤ _
  rw [hsites]
  apply Nat.le_trans _ (Nat.mul_le_mul_right (R^2) (show 5*A+4*stepSizeCoeff M+3 ≤ chargeCoefficient m by
    unfold chargeCoefficient
    change _ ≤ 5*A+4*(stateWidthBound m+1)+3+4*stepSizeCoeff M+_
    omega))
  rw [he]
  omega

end NuSeal.SequentialOracleTM
