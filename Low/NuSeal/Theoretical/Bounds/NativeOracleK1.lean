import Theoretical.Bounds.NativeOraclePlain

/-! K.1 for two ordinary sequential transition tables in the CCA2 experiment. -/
noncomputable section
namespace NuSeal.SequentialOracleTM

open Complexity NativeWork WrapperResources EncodedOriginalNativeRoles
  EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
  EncodedOriginalInstantiatedConfiguration NativeCCA

variable {k₀ k₁ : ℕ} (first : TM k₀) (second : TM k₁)

def plainPair {p c ell tag : ℕ} (base : ClassicalOracleBackend.Primitive (p+1) c)
    (context state t₀ t₁ : ℕ) : ClockedCCA base ell tag where
  context := context
  state := state
  first := plainStage first (p+context) (2+state) t₀
  second := plainStage second ((p+context)+(state+TableLogic.cipherWidth (ell*c) tag)) 1 t₁

def pairBudget : Monomial :=
  ⟨25*(1+chargeCoefficient first.toOracleTM+chargeCoefficient second.toOracleTM),2⟩

theorem plainPair_charge_le {p c ell tag : ℕ} (base : ClassicalOracleBackend.Primitive (p+1) c)
    (context state t₀ t₁ : ℕ) :
    (plainPair (ell := ell) (tag := tag) first second base context state t₀ t₁).charge ≤
      (pairBudget first second).eval (context+state+t₀+t₁) := by
  let L := context+state+t₀+t₁
  let P := 25*(L+1)^2
  have h₀ := plain_charge_le (σ := Frontend.Sig base ell tag) first (p+context) (2+state) t₀
  have h₁ := plain_charge_le (σ := Frontend.Sig base ell tag) second
    ((p+context)+(state+TableLogic.cipherWidth (ell*c) tag)) 1 t₁
  have ht₀ : t₀+(2+state)+3 ≤ 5*(L+1) := by dsimp [L]; omega
  have ht₁ : t₁+1+3 ≤ 5*(L+1) := by dsimp [L]; omega
  have hpow : (5*(L+1))^2 = P := by dsimp [P]; ring
  have hb₀ := Nat.mul_le_mul_left (chargeCoefficient first.toOracleTM) (Nat.pow_le_pow_left ht₀ 2)
  have hb₁ := Nat.mul_le_mul_left (chargeCoefficient second.toOracleTM) (Nat.pow_le_pow_left ht₁ 2)
  rw [hpow] at hb₀ hb₁
  have hL : context+state ≤ P := by
    have hz : L+1 ≤ (L+1)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hp := Nat.mul_le_mul_right ((L+1)^2) (by decide : 1 ≤ 25)
    dsimp [P]
    dsimp [L] at hz ⊢
    omega
  let a := plainPair (ell := ell) (tag := tag) first second base context state t₀ t₁
  have hfst : a.first.charge ≤ chargeCoefficient first.toOracleTM*P := h₀.trans hb₀
  have hsnd : a.second.charge ≤ chargeCoefficient second.toOracleTM*P := h₁.trans hb₁
  change context+state+a.first.charge+a.second.charge ≤ (pairBudget first second).eval L
  have he : (pairBudget first second).eval L =
      P+chargeCoefficient first.toOracleTM*P+chargeCoefficient second.toOracleTM*P := by
    unfold pairBudget Monomial.eval
    dsimp [P]
    ring
  rw [he]
  omega

variable {codeWidth : ℕ → ℕ}
  (obf : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) codeWidth)
  (poly : ClassicalOracleBackend.PolynomialFamily obf)
  (ev : EvaluatorFamily (IOFamily.standard obf poly)) (ot : OTFamily)

/-- A sequential time-and-interface bound for two ordinary TMs tested in the
actual K.1 CCA2 game, with no compilation certificate as a premise. -/
theorem plain_cca2_time_lower_bound {δ σIO σOT : ℝ}
    (so : OTPrivacy ot σOT)
    (ss : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).sourceRole σIO)
    (sg : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).gcRole σIO)
    (perfect : ev.Perfect)
    (hδ : 0 < δ) (hreg : δ < min 1 (min σIO (σOT/(degree (firstSize ot).degree : ℝ))))
    (b e : ℕ) (hb : 0 < b) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ∀ legal : ActualRoleLegalIndex n,
      ∀ context state t₀ t₁,
        let a := plainPair (ell := max 1 n) (tag := n) first second
          (SourceFamily.encryption obf poly ev ot n) context state t₀ t₁
        (inverseThreshold b e n : ℝ) ≤ Stages.gap a.compile legal.1 →
        cap δ n < context+state+t₀+t₁ := by
  obtain ⟨cut, h⟩ := sequential_clock_lower_bound obf poly ev ot so ss sg perfect
    hδ hreg (pairBudget first second) b e hb
  refine ⟨cut, fun n hn legal context state t₀ t₁ high => ?_⟩
  let L := context+state+t₀+t₁
  let base := SourceFamily.encryption obf poly ev ot n
  have bound := plainPair_charge_le (ell := max 1 n) (tag := n) first second base context state t₀ t₁
  exact h n hn legal L _ (bound.trans ((pairBudget first second).eval_mono (Nat.le_add_left L n))) high

end NuSeal.SequentialOracleTM
