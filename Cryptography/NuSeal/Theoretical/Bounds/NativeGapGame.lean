import Theoretical.Bounds.NativeGapDecay
import Theoretical.Bounds.NativeGapSchedule
import Theoretical.Bounds.NativeWorkRecovery

noncomputable section
namespace NuSeal.NativeCCA.SourceFamily
open EncodedOracleDAG FiniteRealLaw WrapperResources NativeWork Filter
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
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

variable {ξ w : ℝ} (hξ : 0 < ξ) (hwpos : 0 < w) (hξw : ξ ≤ w) (hw1 : w < 1)
  (hw : Within (scale w) (stageWork obfuscate hObfuscate evaluator ot source0 source1))

include hξ hwpos hξw hw1 hw in
theorem stretched_threshold :
    ∀ᶠ n : ℕ in atTop, 2*(max 1 n : ℕ)*(inverseThreshold (bitDen ξ n) 0 n:ℝ) +
      SourceCCA.loss obfuscate hObfuscate evaluator ot source0 source1 n ≤ stretched ξ n := by
  let Q n := Frontend.publicCalls (source0 n).program + Frontend.publicCalls (source1 n).program
  let D n := Frontend.decryptCalls (source0 n).program + Frontend.decryptCalls (source1 n).program
  have hQ : Within (scale w) Q := hw.mono fun n => by
    dsimp [Q,stageWork]
    have := Frontend.publicCalls_le (source0 n).program
    have := Frontend.publicCalls_le (source1 n).program
    omega
  have hD : Within (scale w) D := hw.mono fun n => by
    dsimp [D,stageWork]
    have := Frontend.decryptCalls_le (source0 n).program
    have := Frontend.decryptCalls_le (source1 n).program
    omega
  have hid := Within.of_poly (le_scale w) (show PolynomiallyBounded (fun n : ℕ => n) from
    ⟨⟨1,1⟩,fun n => by simp [Monomial.eval]⟩)
  let num n := Q n + (Q n+1)*n + D n
  have hnum : Within (scale w) num := (hQ.add ((hQ.add (Within.const 1)).mul hid)).add hD
  obtain ⟨p,hp⟩ := (hnum.mul ((Within.const 2).mul (within_dyadic hξ hξw)))
  filter_upwards [local_fit p hwpos hw1, eventually_ge_atTop (1:ℕ)] with n hfit hn
  have floor_eq : cap 1 n = 2^n := by
    unfold cap
    rw [Real.rpow_one, Real.rpow_natCast,show (2:ℝ)^n = ((2^n:ℕ):ℝ) by norm_cast, Nat.floor_natCast]
  have hcount : num n*(2*dyadicDen ξ n) ≤ 2^n := (hp n).trans (floor_eq ▸ hfit)
  have hreal : (num n:ℝ)*(2*(dyadicDen ξ n:ℝ)) ≤ (2:ℝ)^n := by exact_mod_cast hcount
  have hd : (0:ℝ) < dyadicDen ξ n := by exact_mod_cast den_pos ξ n
  have hl : SourceCCA.loss obfuscate hObfuscate evaluator ot source0 source1 n = (num n:ℝ)/2^n := by
    unfold SourceCCA.loss SourceTransport.loss
    change (Q n:ℝ)/2^(max 1 n) + ((Q n+1:ℕ):ℝ)*(max 1 n:ℕ)*((2:ℝ)^n)⁻¹ + (D n:ℝ)*((2:ℝ)^n)⁻¹ = _
    rw [max_eq_right hn]
    dsimp only [num]
    push_cast
    ring
  have small : (num n:ℝ)/2^n ≤ 1/(2*(dyadicDen ξ n:ℝ)) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hreal)
  rw [hl,max_eq_right hn]
  apply le_trans _ (dyadic_below ξ n)
  apply le_trans (add_le_add (le_refl _) small)
  unfold inverseThreshold bitDen
  push_cast
  simp only [pow_zero,mul_one]
  field_simp
  nlinarith

end NuSeal.NativeCCA.SourceFamily
