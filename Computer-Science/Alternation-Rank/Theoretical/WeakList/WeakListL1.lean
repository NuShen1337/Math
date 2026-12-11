import Theoretical.WeakList.WeakListL1Helper
import Theoretical.Hierarchy.Toda.TodaSecondLevel
import Theoretical.Hierarchy.Toda.TodaCollapse
import Theoretical.Hierarchy.Toda.TodaSharpEquality
import Theoretical.Hierarchy.Toda.TodaH1
import Theoretical.Hierarchy.Toda.TodaAnswerLanguage
import Theoretical.Hierarchy.Advice.PrefixSecondLevel
import Theoretical.Hierarchy.Advice.PrefixZeroError
import Theoretical.Hierarchy.Advice.PrefixFinder
import Theoretical.Hierarchy.Advice.PrefixTester
import Theoretical.Machines.BitOracle.BitOracleAmplification
import Theoretical.Hierarchy.Advice.OracleAmplification
import Theoretical.Hierarchy.Advice.Lautemann
import Theoretical.Hierarchy.H2.H2Lowness
import Theoretical.Hierarchy.H2.H2Closure

open scoped BigOperators

namespace NPOracle.WeakList

open Polynomial BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
  SATQueryCertificate RawSATBatch AdaptiveSATBlocks ThresholdEncoding
  TodaExistential.Timed FiniteConcentration BatchAdvice BitOracleTime
  BitOracleReplay BitQuerySubstitution PrefixSearch H2Lowness H2Closure
  RandomCutSampling StateTransition Turing

/-- Proof-irrelevant cast on `Transcript` avoiding `Eq.mp` wrappers. -/
def trCast {m n : Nat} (h : m = n) (t : Transcript m) : Transcript n :=
  fun i => t ⟨i.val, h ▸ i.isLt⟩

/-- Proof-irrelevant cast on `Fin` avoiding `Eq.mp` wrappers. -/
def finCast {m n : Nat} (h : m = n) (i : Fin m) : Fin n :=
  ⟨i.val, h ▸ i.isLt⟩

/-- Equivalence induced by `trCast`. -/
def trCastEquiv {m n : Nat} (h : m = n) : Transcript m ≃ Transcript n where
  toFun := trCast h
  invFun := trCast h.symm
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem trCastEquiv_apply {m n : Nat} (h : m = n) (t : Transcript m) :
    trCastEquiv h t = trCast h t := rfl

@[simp] theorem trCastEquiv_symm_apply {m n : Nat} (h : m = n) (t : Transcript n) :
    (trCastEquiv h).symm t = trCast h.symm t := rfl

theorem list_ofFn_trCast {m n : Nat} (h : m = n) (t : Transcript m) :
    List.ofFn (trCast h t) = List.ofFn t := by subst h; rfl

@[simp] theorem trCast_rfl {a : Nat} (t : Transcript a) : trCast rfl t = t := rfl

@[simp] theorem trCast_apply {m n : Nat} (h : m = n) (t : Transcript m) (i : Fin n) :
    trCast h t i = t ⟨i.val, h ▸ i.isLt⟩ := rfl

@[simp] theorem finCast_val {m n : Nat} (h : m = n) (i : Fin m) :
    (finCast h i).val = i.val := rfl

private theorem reindex_fin_event {α β : Type} [Fintype α] {M0 T0 M1 T1 c : Nat}
    (hM : M1 = M0) (hT : T1 = T0) (eq : β → β → Bool) (f : Fin T0 → α → Option β)
    (bad : Option β → Prop)
    (h : c * eventCount (Fin M0 → Fin T0 × α) (fun rs => bad (majorityOpt eq (fun r => f (rs r).1 (rs r).2))) ≤
      Fintype.card (Fin M0 → Fin T0 × α)) :
    c * eventCount (Fin M1 → Fin T1 × α) (fun rs => bad (majorityOpt eq (fun r => f (finCast hT (rs r).1) (rs r).2))) ≤
      Fintype.card (Fin M1 → Fin T1 × α) := by
  subst hM; subst hT; exact h

/-! ### Part 1: Decoupled finite-field probabilistic cores for L1 -/

private theorem l1_marginal_core {s h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    (hirr : Irreducible (monicCandidate h modulus))
    (x₁ x₂ a : Fin s → Coefficients h) (pt : Coefficients h)
    (hpt : quotientValue modulus pt ≠ 0)
    (P : (Fin s → Coefficients h) → Prop) :
    eventCount (Coefficients h × (Fin s → Coefficients h))
        (fun p => P (pinnedCurveWithZero (RingOps.ofBinary h modulus) x₁ a p.2 p.1 pt)) =
      eventCount (Coefficients h × (Fin s → Coefficients h))
        (fun p => P (pinnedCurveWithZero (RingOps.ofBinary h modulus) x₂ a p.2 p.1 pt)) := by
  classical
  have : Fact (Irreducible (monicCandidate h modulus)) := ⟨hirr⟩
  let F := Residue modulus
  obtain ⟨e, _, hmap, _⟩ := quotient_coordinates_exist modulus
  have : Fintype F := Fintype.ofEquiv (Coefficients h) e
  have hhom := hom_ofBinary hh modulus
  let ev (v : Fin s → Coefficients h) : Fin s → F := fun i => e (v i)
  let eVec : (Fin s → Coefficients h) ≃ (Fin s → F) := Equiv.piCongrRight fun _ => e
  let eDom : (Coefficients h × (Fin s → Coefficients h)) ≃ (F × (Fin s → F)) := Equiv.prodCongr e eVec
  have hstep : ∀ (x y : Fin s → Coefficients h),
      eventCount (Coefficients h × (Fin s → Coefficients h))
          (fun p => pinnedCurveWithZero (RingOps.ofBinary h modulus) x a p.2 p.1 pt = y) =
        eventCount (F × (Fin s → F))
          (fun q => pinnedCurveWithZero (RingOps.ofField F) (ev x) (ev a) q.2 q.1 (e pt) = ev y) := by
    intro x y
    rw [← eventCount_congr_equiv eDom]
    refine congrArg (eventCount _) (funext fun p => propext ?_)
    have hpc : ev (pinnedCurveWithZero (RingOps.ofBinary h modulus) x a p.2 p.1 pt) =
        pinnedCurveWithZero (RingOps.ofField F) (ev x) (ev a) (eDom p).2 (eDom p).1 (e pt) := by
      funext i
      dsimp only [ev, eDom, eVec, Equiv.prodCongr_apply, Equiv.piCongrRight_apply, Prod.map_apply]
      rw [hmap, hhom.pinnedCurveWithZero_eq]
      congr 1 <;> first | exact (hmap _).symm | exact funext fun _ => (hmap _).symm
    constructor
    · intro hxy; rw [hxy] at hpc; exact hpc.symm
    · intro hxy; apply eVec.injective; exact hpc.trans hxy
  have hdecomp : ∀ x : Fin s → Coefficients h,
      eventCount (Coefficients h × (Fin s → Coefficients h))
          (fun p => P (pinnedCurveWithZero (RingOps.ofBinary h modulus) x a p.2 p.1 pt)) =
        ∑ y : Fin s → Coefficients h, if P y then
          eventCount (Coefficients h × (Fin s → Coefficients h))
            (fun p => pinnedCurveWithZero (RingOps.ofBinary h modulus) x a p.2 p.1 pt = y) else 0 := by
    intro x
    have hrhs_eq : (∑ y : Fin s → Coefficients h, if P y then
          eventCount (Coefficients h × (Fin s → Coefficients h))
            (fun p => pinnedCurveWithZero (RingOps.ofBinary h modulus) x a p.2 p.1 pt = y) else 0) =
        ∑ y : Fin s → Coefficients h, ∑ p : Coefficients h × (Fin s → Coefficients h),
          if pinnedCurveWithZero (RingOps.ofBinary h modulus) x a p.2 p.1 pt = y ∧ P y then 1 else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hPy : P y
      · simp only [hPy, ↓reduceIte, and_true, eventCount, Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_congr rfl fun p _ => by
          by_cases he : pinnedCurveWithZero (RingOps.ofBinary h modulus) x a p.2 p.1 pt = y <;> simp [he]
      · simp [hPy]
    rw [hrhs_eq, Finset.sum_comm]
    simp only [eventCount, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : ∀ y : Fin s → Coefficients h,
        (if pinnedCurveWithZero (RingOps.ofBinary h modulus) x a p.2 p.1 pt = y ∧ P y then 1 else 0) =
        if pinnedCurveWithZero (RingOps.ofBinary h modulus) x a p.2 p.1 pt = y then
          (if P y then 1 else 0) else 0 := fun y => by
      by_cases h1 : pinnedCurveWithZero (RingOps.ofBinary h modulus) x a p.2 p.1 pt = y <;>
        by_cases h2 : P y <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [hdecomp x₁, hdecomp x₂]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hPy : P y
  · simp only [hPy, ↓reduceIte, hstep x₁ y, hstep x₂ y]
    exact pinnedCurveWithZero_marginal_indep (ev x₁) (ev x₂) (ev a) (ev y) (by rwa [hmap])
  · simp only [hPy, ↓reduceIte]

private theorem l1_curve_prob_core {n s h B J D W tCZ cA H ρInv : Nat}
    (hh : 0 < h) (hD : 0 < D) (hρ : 1 ≤ ρInv)
    (hJ : sudanJ B D ρInv ≤ J) (hW : W = sudanW J ρInv)
    (hQ : 100000 * J ≤ 2 ^ h - 1)
    (htCZ : czRounds ((D + 1) * (W / D) ^ 2) ≤ tCZ)
    (modulus : Coefficients h) (hirr : Irreducible (monicCandidate h modulus))
    (Z : MvPolynomial (Fin s) (Residue modulus)) (hZ : 2 * Z.totalDegree ≤ D)
    (A_raw : (Fin s → Coefficients h) → Transcript cA → Fin B → Option (Coefficients h))
    (hhit : Fintype.card ((Fin s → Coefficients h) × Transcript cA) ≤
      ρInv * eventCount ((Fin s → Coefficients h) × Transcript cA) (fun p =>
        ∃ b : Fin B, (A_raw p.1 p.2 b).map (quotientValue modulus) =
          some (MvPolynomial.eval (fun i => quotientValue modulus (p.1 i)) Z)))
    (targets : Transcript n → Fin H → Fin s → Coefficients h) :
    let T := checkpointCount (n + H)
    let M := majorityReps H
    ∃ (cpsA : Fin T → Fin s → Coefficients h) (cpsZ : Fin T → Coefficients h),
      (∀ i, quotientValue modulus (cpsZ i) =
        MvPolynomial.eval (fun r => quotientValue modulus (cpsA i r)) Z) ∧
      ∀ (x : Transcript n) (m : Fin H),
        let RawCoin := Fin T × Coefficients h × (Fin s → Coefficients h) ×
          (Fin J → Transcript cA) × (Fin tCZ → Coefficients h)
        let decodeOne (rc : RawCoin) : Option (Coefficients h) :=
          localDecoder (RingOps.ofBinary h modulus) (D := D) (W := W) h (binAbscissas h J)
            (fun j => A_raw (pinnedCurveWithZero (RingOps.ofBinary h modulus)
              (targets x m) (cpsA rc.1) rc.2.2.1 rc.2.1 (binAbscissas h J j)) (rc.2.2.2.1 j))
            rc.2.2.2.2 rc.2.1 (cpsZ rc.1)
        100 * (H + 1) * eventCount (Fin M → RawCoin) (fun rs =>
          ∃ err, majorityOpt (fun u v => decide (Uniform.coeffs u = Uniform.coeffs v)) (fun r => decodeOne (rs r)) ≠
            some err ∧ quotientValue modulus err =
              MvPolynomial.eval (fun r => quotientValue modulus (targets x m r)) Z) ≤
          Fintype.card (Fin M → RawCoin) := by
  classical
  intro T M
  have : Fact (Irreducible (monicCandidate h modulus)) := ⟨hirr⟩
  let F := Residue modulus
  obtain ⟨e, _, hmap, _⟩ := quotient_coordinates_exist modulus
  have : Fintype F := Fintype.ofEquiv (Coefficients h) e
  have : CharP F 2 := residue_charP modulus
  have hcardF : Fintype.card F = 2 ^ h := by rw [← Fintype.card_congr e]; simp
  have hhom := hom_ofBinary hh modulus
  let eVec : (Fin s → Coefficients h) ≃ (Fin s → F) := Equiv.piCongrRight fun _ => e
  let ePts : (Fin tCZ → Coefficients h) ≃ (Fin tCZ → F) := Equiv.piCongrRight fun _ => e
  let A_F (u : Fin s → F) (r : Transcript cA) (b : Fin B) : Option F :=
    (A_raw (eVec.symm u) r b).map e
  have hhit_F : Fintype.card ((Fin s → F) × Transcript cA) ≤
      ρInv * eventCount ((Fin s → F) × Transcript cA) (fun p => ListHits (A_F p.1 p.2) (MvPolynomial.eval p.1 Z)) := by
    let eDom := Equiv.prodCongr eVec (Equiv.refl (Transcript cA))
    rw [← Fintype.card_congr eDom, ← eventCount_congr_equiv eDom]
    refine hhit.trans (Nat.mul_le_mul_left _ (eventCount_mono ?_))
    rintro ⟨u, r⟩ ⟨b, hb⟩
    refine ⟨b, ?_⟩
    dsimp only [A_F, eDom]
    rw [show (eVec.prodCongr (Equiv.refl (Transcript cA)) (u, r)).1 = eVec u from rfl,
      show (eVec.prodCongr (Equiv.refl (Transcript cA)) (u, r)).2 = r from rfl,
      eVec.symm_apply_apply]
    have hval : (eVec u) = fun i => quotientValue modulus (u i) := funext fun i => hmap (u i)
    rw [hval]
    cases ha : A_raw u r b with
    | none => rw [ha] at hb; cases hb
    | some c => rw [ha] at hb; simp only [Option.map_some, Option.some.injEq] at hb ⊢; exact (hmap c).trans hb
  have hJ1 : J + 1 ≤ 2 ^ h := by have := Nat.two_pow_pos h; omega
  obtain ⟨hpts_inj, hpts_nz⟩ := binAbscissas_inj_nz modulus (J := J) hJ1
  have ⟨hm_lt, hW_le⟩ := sudan_params_valid hD hρ hJ
  subst hW
  have herr_lt := sudan_l1_error_lt (Q := 2 ^ h) hD hρ hJ hQ htCZ
  let SubCoin := (F × (Fin s → F)) × ((Fin J → Transcript cA) × (Fin tCZ → F))
  let badF (x₀ a : Fin s → F) (sc : SubCoin) : Prop :=
    localDecoder (RingOps.ofField F) (D := D) (W := sudanW J ρInv) h
      (fun j => e (binAbscissas h J j))
      (fun j => A_F (pinnedCurveWithZero (RingOps.ofField F) x₀ a sc.1.2 sc.1.1
        (e (binAbscissas h J j))) (sc.2.1 j))
      sc.2.2 sc.1.1 (MvPolynomial.eval a Z) ≠ some (MvPolynomial.eval x₀ Z)
  have hld (x₀ : Fin s → F) : prob (X := (Fin s → F) × SubCoin) (fun p => badF x₀ p.1 p.2) < 1 / 100 := by
    have h1 := localDecoder_error_bound (t := tCZ) hD hh hcardF hm_lt ρInv hρ hW_le Z hZ A_F hhit_F
      (fun j => quotientValue modulus (binAbscissas h J j)) hpts_inj hpts_nz x₀
    simp_rw [← hmap] at h1
    rw [hcardF] at h1
    push_cast at h1 herr_lt ⊢
    exact h1.trans_lt herr_lt
  let Xdom := Transcript n × Fin H
  let g (p : Xdom) (a : Fin s → F) : ℝ := 1 - prob (X := SubCoin) (badF (eVec (targets p.1 p.2)) a)
  have hg0 (p : Xdom) (a : Fin s → F) : 0 ≤ g p a := by
    dsimp only [g, prob]; rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    exact Nat.cast_le.mpr (by unfold eventCount; exact Finset.card_le_univ _)
  have hg1 (p : Xdom) (a : Fin s → F) : g p a ≤ 1 := by
    dsimp only [g, prob]
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (eventCount SubCoin (badF (eVec (targets p.1 p.2)) a)))
      (Nat.cast_nonneg (α := ℝ) (Fintype.card SubCoin))]
  have hgmean (p : Xdom) : (99 / 100 : ℝ) ≤ uniformMean (g p) := by
    have hcA : (0 : ℝ) < Fintype.card (Fin s → F) := Nat.cast_pos.mpr Fintype.card_pos
    have hcS : (0 : ℝ) < Fintype.card SubCoin := Nat.cast_pos.mpr Fintype.card_pos
    have hmean_eq : uniformMean (g p) = 1 - prob (X := (Fin s → F) × SubCoin)
        (fun q => badF (eVec (targets p.1 p.2)) q.1 q.2) := by
      unfold uniformMean uniformPrior
      simp only [g, prob]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, ← Finset.sum_div, Fintype.card_prod, Nat.cast_mul]
      have hsum : (∑ a : Fin s → F, eventCount SubCoin (badF (eVec (targets p.1 p.2)) a)) =
          eventCount ((Fin s → F) × SubCoin) (fun q => badF (eVec (targets p.1 p.2)) q.1 q.2) := by
        rw [← eventCount_prod_sum]
        exact eventCount_congr_equiv (Equiv.prodComm SubCoin (Fin s → F))
          (fun q => badF (eVec (targets p.1 p.2)) q.1 q.2)
      rw [← Nat.cast_sum, hsum, mul_sub, inv_mul_cancel₀ hcA.ne', inv_mul_eq_div, div_div,
        show Fintype.card ((Fin s → F) × SubCoin) = Fintype.card (Fin s → F) * Fintype.card SubCoin from Fintype.card_prod _ _,
        show Fintype.card SubCoin = Fintype.card (F × (Fin s → F)) * Fintype.card ((Fin J → Transcript cA) × (Fin tCZ → F)) from Fintype.card_prod _ _,
        Nat.cast_mul, Nat.cast_mul]
      ring
    rw [hmean_eq]; linarith [hld (eVec (targets p.1 p.2))]
  have hXcard : Fintype.card Xdom ≤ 2 ^ (n + H) := by
    simp only [Xdom, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
  obtain ⟨cpsF, hcpsF⟩ := checkpoint_fixing (n + H) hXcard g hg0 hg1 hgmean
  let cpsA : Fin T → Fin s → Coefficients h := fun i => eVec.symm (cpsF i)
  let cpsZ : Fin T → Coefficients h := fun i => e.symm (MvPolynomial.eval (cpsF i) Z)
  refine ⟨cpsA, cpsZ, fun i => ?_, fun x m => ?_⟩
  · dsimp only [cpsA, cpsZ]
    rw [← hmap, e.apply_symm_apply]
    exact congrArg (fun f => MvPolynomial.eval f Z) (funext fun r => by
      change cpsF i r = quotientValue modulus (e.symm (cpsF i r))
      rw [← hmap, e.apply_symm_apply])
  · intro RawCoin decodeOne
    let ansC : Coefficients h := e.symm (MvPolynomial.eval (eVec (targets x m)) Z)
    have hansC : quotientValue modulus ansC = MvPolynomial.eval (fun r => quotientValue modulus (targets x m r)) Z := by
      rw [← hmap, e.apply_symm_apply]
      exact congrArg (fun f => MvPolynomial.eval f Z) (funext fun r => by
        dsimp only [eVec]; exact hmap _)
    let eRaw : RawCoin ≃ Fin T × SubCoin :=
      { toFun := fun rc => (rc.1, ((e rc.2.1, eVec rc.2.2.1), (rc.2.2.2.1, ePts rc.2.2.2.2)))
        invFun := fun q => (q.1, e.symm q.2.1.1, eVec.symm q.2.1.2, q.2.2.1, ePts.symm q.2.2.2)
        left_inv := fun ⟨_, _, _, _, _⟩ => by simp
        right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ => by simp }
    have hdec_eq (rc : RawCoin) :
        (decodeOne rc ≠ some ansC) ↔ badF (eVec (targets x m)) (cpsF rc.1) (eRaw rc).2 := by
      have h1 : (decodeOne rc).map (quotientValue modulus) =
          localDecoder (RingOps.ofField F) (D := D) (W := sudanW J ρInv) h
            (fun j => e (binAbscissas h J j))
            (fun j => A_F (pinnedCurveWithZero (RingOps.ofField F) (eVec (targets x m)) (cpsF rc.1)
              (eVec rc.2.2.1) (e rc.2.1) (e (binAbscissas h J j))) (rc.2.2.2.1 j))
            (ePts rc.2.2.2.2) (e rc.2.1) (MvPolynomial.eval (cpsF rc.1) Z) := by
        dsimp only [decodeOne]
        rw [hhom.localDecoder_eq]
        have heq_t0 : quotientValue modulus rc.2.1 = e rc.2.1 := (hmap _).symm
        have heq_z : quotientValue modulus (cpsZ rc.1) = MvPolynomial.eval (cpsF rc.1) Z := by
          rw [← hmap, e.apply_symm_apply]
        have heq_pts : quotientValue modulus ∘ binAbscissas h J = fun j => e (binAbscissas h J j) :=
          funext fun j => (hmap _).symm
        have heq_rs : quotientValue modulus ∘ rc.2.2.2.2 = ePts rc.2.2.2.2 :=
          funext fun k => (hmap _).symm
        have heq_lists : (fun j b => (A_raw (pinnedCurveWithZero (RingOps.ofBinary h modulus)
              (targets x m) (cpsA rc.1) rc.2.2.1 rc.2.1 (binAbscissas h J j)) (rc.2.2.2.1 j) b).map
              (quotientValue modulus)) =
            (fun j => A_F (pinnedCurveWithZero (RingOps.ofField F) (eVec (targets x m)) (cpsF rc.1)
              (eVec rc.2.2.1) (e rc.2.1) (e (binAbscissas h J j))) (rc.2.2.2.1 j)) := by
          funext j b
          dsimp only [A_F]
          have hpc : eVec (pinnedCurveWithZero (RingOps.ofBinary h modulus)
              (targets x m) (cpsA rc.1) rc.2.2.1 rc.2.1 (binAbscissas h J j)) =
              pinnedCurveWithZero (RingOps.ofField F) (eVec (targets x m)) (cpsF rc.1)
                (eVec rc.2.2.1) (e rc.2.1) (e (binAbscissas h J j)) := by
            funext r
            change e (pinnedCurveWithZero (RingOps.ofBinary h modulus)
              (targets x m) (cpsA rc.1) rc.2.2.1 rc.2.1 (binAbscissas h J j) r) = _
            rw [hmap, hhom.pinnedCurveWithZero_eq]
            congr 1
            · exact funext fun i => (hmap _).symm
            · exact funext fun i => by change quotientValue modulus (e.symm (cpsF rc.1 i)) = cpsF rc.1 i; rw [← hmap, e.apply_symm_apply]
            · exact funext fun i => (hmap _).symm
            · exact (hmap _).symm
          rw [← hpc, eVec.symm_apply_apply]
          cases A_raw _ _ _ <;> simp [hmap]
        rw [heq_t0, heq_z, heq_pts, heq_rs, heq_lists]
      dsimp only [badF, eRaw, Equiv.coe_fn_mk]
      rw [← h1]
      cases hdo : decodeOne rc with
      | none => simp
      | some v =>
        simp only [Option.map_some, ne_eq, Option.some.injEq]
        rw [← hmap]; constructor
        · intro hne heq; exact hne (e.injective (heq.trans (e.apply_symm_apply _).symm))
        · intro hne heq; exact hne (by rw [heq]; exact e.apply_symm_apply _)
    have herr1 : 3 * eventCount RawCoin (fun rc => decodeOne rc ≠ some ansC) ≤ Fintype.card RawCoin := by
      have habst : ∀ (K : Nat) (SC : Type) [Fintype SC] [Nonempty SC]
          (f : Fin K → SC → Prop) (_ : (9 / 10 : ℝ) * K ≤ ∑ i : Fin K, (1 - (eventCount SC (f i) : ℝ) / Fintype.card SC)),
          3 * eventCount (Fin K × SC) (fun q => f q.1 q.2) ≤ Fintype.card (Fin K × SC) := by
        intro K SC _ _ f h9
        have hcS : (0 : ℝ) < Fintype.card SC := Nat.cast_pos.mpr Fintype.card_pos
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.sum_div] at h9
        have hle : (∑ i : Fin K, (eventCount SC (f i) : ℝ)) ≤ (1 / 10 : ℝ) * K * Fintype.card SC :=
          (div_le_iff₀ hcS).mp (by linarith)
        have hcnt : eventCount (Fin K × SC) (fun q => f q.1 q.2) = ∑ i : Fin K, eventCount SC (f i) := by
          rw [← eventCount_prod_sum]
          exact eventCount_congr_equiv (Equiv.prodComm (Fin K) SC) (fun q => f q.2 q.1)
        rw [hcnt, Fintype.card_prod, Fintype.card_fin]
        have h3r : (3 : ℝ) * (∑ i : Fin K, (eventCount SC (f i) : ℝ)) ≤ (K : ℝ) * Fintype.card SC := by
          nlinarith [Nat.cast_nonneg (α := ℝ) K, hcS]
        rw [← Nat.cast_sum] at h3r
        exact_mod_cast h3r
      have hcnt_eq : eventCount RawCoin (fun rc => decodeOne rc ≠ some ansC) =
          eventCount (Fin T × SubCoin) (fun q => badF (eVec (targets x m)) (cpsF q.1) q.2) := by
        rw [← eventCount_congr_equiv eRaw (fun q => badF (eVec (targets x m)) (cpsF q.1) q.2)]
        exact congrArg (eventCount RawCoin) (funext fun rc => propext (hdec_eq rc))
      rw [hcnt_eq, Fintype.card_congr eRaw]
      exact habst T SubCoin (fun i sc => badF (eVec (targets x m)) (cpsF i) sc) (hcpsF (x, m))
    have hamp := majorityOpt_amplify (fun u v : Coefficients h => decide (Uniform.coeffs u = Uniform.coeffs v))
      encField_eq_iff decodeOne ansC herr1 H
    refine (Nat.mul_le_mul_left _ (eventCount_mono ?_)).trans hamp
    rintro rs ⟨err, hne, herr_eq⟩
    have heq : err = ansC := e.injective ((hmap err).trans (herr_eq.trans hansC.symm |>.trans (hmap ansC).symm))
    rwa [← heq]

/-! ### Part 2: L1 single-batch reduction and `TwoSidedAdvice` construction -/

set_option maxHeartbeats 400000 in
private noncomputable def l1_single_batch_of_caps {L : List Bool → Prop} (I : WeakListInterface L)
    (dCapP jCapP tCZP kTCapP tCapP mCapP : Polynomial Nat)
    (D J W kT M : Nat → Nat)
    (hD_eq : ∀ n, D n = l1D (I.base.deg.eval n))
    (hJ_eq : ∀ n, J n = l1J (I.alg.listSize.eval n) (I.base.deg.eval n) (I.alg.rhoInv.eval n))
    (hW_eq : ∀ n, W n = l1W (I.alg.listSize.eval n) (I.base.deg.eval n) (I.alg.rhoInv.eval n))
    (hkT_eq : ∀ n, kT n = checkpointLog (n + I.base.targets.eval n))
    (hM_eq : ∀ n, M n = majorityReps (I.base.targets.eval n))
    (hD_le : ∀ n, D n ≤ dCapP.eval n)
    (hJ_le : ∀ n, J n ≤ jCapP.eval n)
    (hkT_le : ∀ n, kT n ≤ kTCapP.eval n)
    (hT_le : ∀ n, 2 ^ kT n ≤ tCapP.eval n)
    (hM_le : ∀ n, M n ≤ mCapP.eval n)
    (htCZ_ge : ∀ n, czRounds ((D n + 1) * (W n / D n) ^ 2) ≤ tCZP.eval n) :
    AdvisedSingleBatch L := by
  let sP := I.base.dim
  let hP := I.base.fieldBits
  let dP := I.base.deg
  let HP := I.base.targets
  let BP := I.alg.listSize
  let ρP := I.alg.rhoInv
  let cAP := I.alg.coins
  let qAP := I.alg.slots
  let T (n : Nat) := 2 ^ kT n
  let oneCoinP : Polynomial Nat := kTCapP + (hP + (sP * hP + (jCapP * cAP + tCZP * hP)))
  let advLenP : Polynomial Nat := hP + (I.base.advLen + (I.alg.advLen + (tCapP * (sP * hP) + tCapP * hP)))
  let coinsP : Polynomial Nat := (HP * mCapP) * oneCoinP
  let slotsP : Polynomial Nat := ((HP * mCapP) * jCapP) * qAP
  let r1Len (n : Nat) := I.base.advLen.eval n + (I.alg.advLen.eval n +
    (tCapP.eval n * (sP.eval n * hP.eval n) + tCapP.eval n * hP.eval n))
  let c1Len (n : Nat) := kTCapP.eval n + (hP.eval n +
    (sP.eval n * hP.eval n + (jCapP.eval n * cAP.eval n + tCZP.eval n * hP.eval n)))
  have ha_eq (n : Nat) : advLenP.eval n = hP.eval n + r1Len n := by
    simp only [advLenP, r1Len, eval_add, eval_mul]
  have ho_eq (n : Nat) : oneCoinP.eval n = c1Len n := by
    simp only [oneCoinP, c1Len, eval_add, eval_mul]
  have hc_eq (n : Nat) : coinsP.eval n = (HP.eval n * mCapP.eval n) * oneCoinP.eval n := by
    simp only [coinsP, eval_mul]
  have hs_eq (n : Nat) : slotsP.eval n = ((HP.eval n * mCapP.eval n) * jCapP.eval n) * qAP.eval n := by
    simp only [slotsP, eval_mul]
  have _ := hD_le
  -- Helper unpackers on `adv` and `oneCoin`.
  let uMod (n : Nat) (a : Transcript (advLenP.eval n)) : Coefficients (hP.eval n) :=
    transcriptToCoeff (hP.eval n) (readPair (m := hP.eval n) (n := r1Len n) (trCast (ha_eq n) a)).1
  let uRest1 (n : Nat) (a : Transcript (advLenP.eval n)) : Transcript (r1Len n) :=
    (readPair (m := hP.eval n) (n := r1Len n) (trCast (ha_eq n) a)).2
  let uEmbAdv (n : Nat) (a : Transcript (advLenP.eval n)) := (readPair (m := I.base.advLen.eval n) (uRest1 n a)).1
  let uAlgAdv (n : Nat) (a : Transcript (advLenP.eval n)) :=
    (readPair (m := I.alg.advLen.eval n) (readPair (m := I.base.advLen.eval n) (uRest1 n a)).2).1
  let uCpA (n : Nat) (a : Transcript (advLenP.eval n)) (i : Fin (tCapP.eval n)) :=
    transcriptToFieldVec (sP.eval n) (hP.eval n)
      (AdaptiveSATBlocks.readTable (readPair (m := tCapP.eval n * (sP.eval n * hP.eval n))
        (readPair (m := I.alg.advLen.eval n) (readPair (m := I.base.advLen.eval n) (uRest1 n a)).2).2).1 i)
  let uCpZ (n : Nat) (a : Transcript (advLenP.eval n)) (i : Fin (tCapP.eval n)) :=
    transcriptToCoeff (hP.eval n)
      (AdaptiveSATBlocks.readTable (readPair (m := tCapP.eval n * (sP.eval n * hP.eval n))
        (readPair (m := I.alg.advLen.eval n) (readPair (m := I.base.advLen.eval n) (uRest1 n a)).2).2).2 i)
  let uCopy (n : Nat) (r : Transcript (coinsP.eval n)) (mr : Fin (HP.eval n * mCapP.eval n)) :
      Transcript (oneCoinP.eval n) :=
    AdaptiveSATBlocks.readTable (m := HP.eval n * mCapP.eval n) (n := oneCoinP.eval n) (trCast (hc_eq n) r) mr
  let cParts (n : Nat) (c : Transcript (oneCoinP.eval n)) :=
    let p1 := readPair (m := kTCapP.eval n) (trCast (ho_eq n) c)
    let p2 := readPair (m := hP.eval n) p1.2
    let p3 := readPair (m := sP.eval n * hP.eval n) p2.2
    let p4 := readPair (m := jCapP.eval n * cAP.eval n) p3.2
    (bitsToFin (fun i : Fin (kT n) => p1.1 ⟨i.val, i.isLt.trans_le (hkT_le n)⟩),
      transcriptToCoeff (hP.eval n) p2.1,
      transcriptToFieldVec (sP.eval n) (hP.eval n) p3.1,
      fun j : Fin (J n) => AdaptiveSATBlocks.readTable p4.1 ⟨j.val, j.isLt.trans_le (hJ_le n)⟩,
      transcriptToFieldVec (tCZP.eval n) (hP.eval n) p4.2)
  let curvePt (n : Nat) (x : Transcript n) (a : Transcript (advLenP.eval n)) (r : Transcript (coinsP.eval n))
      (mr : Fin (HP.eval n * mCapP.eval n)) (j : Fin (J n)) : Fin (sP.eval n) → Coefficients (hP.eval n) :=
    let cp := cParts n (uCopy n r mr)
    let mod := uMod n a
    let tgt := I.base.embTarget n x (uEmbAdv n a) mod (finProdFinEquiv.symm mr).1
    pinnedCurveWithZero (RingOps.ofBinary (hP.eval n) mod) tgt
      (uCpA n a ⟨cp.1.val, cp.1.isLt.trans_le (hT_le n)⟩) cp.2.2.1 cp.2.1
      (binAbscissas (hP.eval n) (J n) j)
  let askFn (n : Nat) (x : Transcript n) (a : Transcript (advLenP.eval n)) (r : Transcript (coinsP.eval n))
      (slot : Fin (slotsP.eval n)) : List Bool :=
    let p1 := finProdFinEquiv.symm (finCast (hs_eq n) slot)
    let p2 := finProdFinEquiv.symm p1.1
    if hj : p2.2.val < J n then
      let j : Fin (J n) := ⟨p2.2.val, hj⟩
      let cp := cParts n (uCopy n r p2.1)
      I.alg.ask n (curvePt n x a r p2.1 j) (cp.2.2.2.1 j) (uAlgAdv n a) (uMod n a) p1.2
    else []
  let decideFn (n : Nat) (x : Transcript n) (a : Transcript (advLenP.eval n)) (r : Transcript (coinsP.eval n))
      (ans : Transcript (slotsP.eval n)) : Bool :=
    let ans' := trCast (hs_eq n) ans
    let mod := uMod n a
    let vals : Fin (HP.eval n) → Coefficients (hP.eval n) := fun m =>
      (majorityOpt (fun u v => decide (Uniform.coeffs u = Uniform.coeffs v)) fun rep : Fin (M n) =>
        let repC : Fin (mCapP.eval n) := ⟨rep.val, rep.isLt.trans_le (hM_le n)⟩
        let mr : Fin (HP.eval n * mCapP.eval n) := finProdFinEquiv (m, repC)
        let cp := cParts n (uCopy n r mr)
        let lists : Fin (J n) → Fin (BP.eval n) → Option (Coefficients (hP.eval n)) := fun j =>
          let jC : Fin (jCapP.eval n) := ⟨j.val, j.isLt.trans_le (hJ_le n)⟩
          let slotAns : Transcript (qAP.eval n) := fun q =>
            ans' (finProdFinEquiv (finProdFinEquiv (mr, jC), q))
          I.alg.listOut n (curvePt n x a r mr j) (cp.2.2.2.1 j) (uAlgAdv n a) mod slotAns
        localDecoder (RingOps.ofBinary (hP.eval n) mod) (D := D n) (W := W n) (hP.eval n)
          (binAbscissas (hP.eval n) (J n)) lists cp.2.2.2.2 cp.2.1
          (uCpZ n a ⟨cp.1.val, cp.1.isLt.trans_le (hT_le n)⟩)).getD (fun _ => 0)
    I.base.embCombine n x (uEmbAdv n a) mod vals
  -- Construct noncomputable advice row per length `n`.
  have hadv_ex (n : Nat) : ∃ (a : Transcript (advLenP.eval n)),
      uMod n a = I.base.modulus n ∧ uEmbAdv n a = I.base.embAdv n ∧ uAlgAdv n a = I.alg.adv n ∧
      (I.base.cut ≤ n →
        ∀ (x : Transcript n) (m : Fin (HP.eval n)),
          let RawCoin := Fin (T n) × Coefficients (hP.eval n) × (Fin (sP.eval n) → Coefficients (hP.eval n)) ×
            (Fin (J n) → Transcript (cAP.eval n)) × (Fin (tCZP.eval n) → Coefficients (hP.eval n))
          let dec (rc : RawCoin) := localDecoder (RingOps.ofBinary (hP.eval n) (I.base.modulus n))
            (D := D n) (W := W n) (hP.eval n) (binAbscissas (hP.eval n) (J n))
            (fun j =>
              let pt := pinnedCurveWithZero (RingOps.ofBinary (hP.eval n) (I.base.modulus n))
                (I.base.embTarget n x (I.base.embAdv n) (I.base.modulus n) m)
                (uCpA n a ⟨rc.1.val, rc.1.isLt.trans_le (hT_le n)⟩) rc.2.2.1 rc.2.1
                (binAbscissas (hP.eval n) (J n) j)
              I.alg.listOut n pt (rc.2.2.2.1 j) (I.alg.adv n) (I.base.modulus n)
                (fun q => answerBit (I.alg.ask n pt (rc.2.2.2.1 j) (I.alg.adv n) (I.base.modulus n) q)))
            rc.2.2.2.2 rc.2.1 (uCpZ n a ⟨rc.1.val, rc.1.isLt.trans_le (hT_le n)⟩)
          100 * (HP.eval n + 1) * eventCount (Fin (M n) → RawCoin) (fun rs =>
            ∃ err, majorityOpt (fun u v => decide (Uniform.coeffs u = Uniform.coeffs v)) (fun r => dec (rs r)) ≠
              some err ∧ quotientValue (I.base.modulus n) err =
                MvPolynomial.eval (fun r => quotientValue (I.base.modulus n)
                  (I.base.embTarget n x (I.base.embAdv n) (I.base.modulus n) m r)) (I.base.poly n)) ≤
            Fintype.card (Fin (M n) → RawCoin)) := by
    let packAdv (tabA : Fin (tCapP.eval n) → Fin (sP.eval n) → Coefficients (hP.eval n))
        (tabZ : Fin (tCapP.eval n) → Coefficients (hP.eval n)) :
        {a : Transcript (advLenP.eval n) // uMod n a = I.base.modulus n ∧
          uEmbAdv n a = I.base.embAdv n ∧ uAlgAdv n a = I.alg.adv n ∧
          (∀ i, uCpA n a i = tabA i) ∧ (∀ i, uCpZ n a i = tabZ i)} := by
      let tA := (readTableEquiv (tCapP.eval n) (sP.eval n * hP.eval n)).symm
        (fun i => (transcriptToFieldVecEquiv (sP.eval n) (hP.eval n)).symm (tabA i))
      let tZ := (readTableEquiv (tCapP.eval n) (hP.eval n)).symm (fun i => vectorCode (hP.eval n) (tabZ i))
      let p4 := (readPairEquiv (tCapP.eval n * (sP.eval n * hP.eval n)) (tCapP.eval n * hP.eval n)).symm (tA, tZ)
      let p3 := (readPairEquiv (I.alg.advLen.eval n) (tCapP.eval n * (sP.eval n * hP.eval n) + tCapP.eval n * hP.eval n)).symm (I.alg.adv n, p4)
      let p2 := (readPairEquiv (I.base.advLen.eval n) (I.alg.advLen.eval n + (tCapP.eval n * (sP.eval n * hP.eval n) + tCapP.eval n * hP.eval n))).symm (I.base.embAdv n, p3)
      let p1 := (readPairEquiv (hP.eval n) (r1Len n)).symm (vectorCode (hP.eval n) (I.base.modulus n), p2)
      let a : Transcript (advLenP.eval n) := trCast (ha_eq n).symm p1
      have hp1 : readPair (m := hP.eval n) (n := r1Len n) (trCast (ha_eq n) a) =
          (vectorCode (hP.eval n) (I.base.modulus n), p2) :=
        (readPairEquiv (hP.eval n) (r1Len n)).apply_symm_apply _
      have hp2 : readPair (m := I.base.advLen.eval n) p2 = (I.base.embAdv n, p3) :=
        (readPairEquiv (I.base.advLen.eval n) _).apply_symm_apply _
      have hp3 : readPair (m := I.alg.advLen.eval n) p3 = (I.alg.adv n, p4) :=
        (readPairEquiv (I.alg.advLen.eval n) _).apply_symm_apply _
      have hp4 : readPair (m := tCapP.eval n * (sP.eval n * hP.eval n)) p4 = (tA, tZ) :=
        (readPairEquiv (tCapP.eval n * (sP.eval n * hP.eval n)) _).apply_symm_apply _
      have htA : ∀ i, AdaptiveSATBlocks.readTable tA i = (transcriptToFieldVecEquiv (sP.eval n) (hP.eval n)).symm (tabA i) :=
        congrFun ((readTableEquiv (tCapP.eval n) (sP.eval n * hP.eval n)).apply_symm_apply _)
      have htZ : ∀ i, AdaptiveSATBlocks.readTable tZ i = vectorCode (hP.eval n) (tabZ i) :=
        congrFun ((readTableEquiv (tCapP.eval n) (hP.eval n)).apply_symm_apply _)
      refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [uMod]; rw [hp1]; exact (vectorCode _).symm_apply_apply _
      · dsimp only [uEmbAdv, uRest1]; rw [hp1]; exact congrArg Prod.fst hp2
      · dsimp only [uAlgAdv, uRest1]; rw [hp1]; dsimp only; rw [hp2]; exact congrArg Prod.fst hp3
      · intro i; dsimp only [uCpA, uRest1]; rw [hp1]; dsimp only; rw [hp2]; dsimp only; rw [hp3]; dsimp only; rw [hp4]; dsimp only; rw [htA i]
        exact (transcriptToFieldVecEquiv (sP.eval n) (hP.eval n)).apply_symm_apply (tabA i)
      · intro i; dsimp only [uCpZ, uRest1]; rw [hp1]; dsimp only; rw [hp2]; dsimp only; rw [hp3]; dsimp only; rw [hp4]; dsimp only; rw [htZ i]
        exact (vectorCode _).symm_apply_apply _
    by_cases hge : I.base.cut ≤ n
    · obtain ⟨cpsA0, cpsZ0, _, hok0⟩ := l1_curve_prob_core (J := J n) (W := W n) (I.base.posBits n hge)
        (by rw [hD_eq]; simp [l1D, sudanD]) (I.alg.rhoPos n hge)
        (by rw [hJ_eq, hD_eq]; exact le_rfl) (by rw [hW_eq, hJ_eq]; rfl)
        (by rw [hJ_eq]; exact I.fieldLarge n hge) (htCZ_ge n)
        (I.base.modulus n) (I.base.irred n hge) (I.base.poly n)
        (by have := I.base.polyDeg n; rw [hD_eq]; simp [l1D, sudanD]; omega)
        (fun pt r => I.alg.listOut n pt r (I.alg.adv n) (I.base.modulus n)
          (fun q => answerBit (I.alg.ask n pt r (I.alg.adv n) (I.base.modulus n) q)))
        (I.alg.hit n hge) (fun x m => I.base.embTarget n x (I.base.embAdv n) (I.base.modulus n) m)
      have hTeq : T n = checkpointCount (n + HP.eval n) := congrArg (2 ^ ·) (hkT_eq n)
      let cpsA : Fin (T n) → Fin (sP.eval n) → Coefficients (hP.eval n) := fun i => cpsA0 (finCast hTeq i)
      let cpsZ : Fin (T n) → Coefficients (hP.eval n) := fun i => cpsZ0 (finCast hTeq i)
      let tabA (i : Fin (tCapP.eval n)) := if hi : i.val < T n then cpsA ⟨i.val, hi⟩ else fun _ _ => 0
      let tabZ (i : Fin (tCapP.eval n)) := if hi : i.val < T n then cpsZ ⟨i.val, hi⟩ else fun _ => 0
      obtain ⟨a, hm, he, ha, hta, htz⟩ := packAdv tabA tabZ
      have hta' (i : Fin (T n)) : uCpA n a ⟨i.val, i.isLt.trans_le (hT_le n)⟩ = cpsA i := by
        rw [hta]; change (if hi : i.val < T n then cpsA ⟨i.val, hi⟩ else _) = cpsA i; rw [dite_eq_left i.isLt]
      have htz' (i : Fin (T n)) : uCpZ n a ⟨i.val, i.isLt.trans_le (hT_le n)⟩ = cpsZ i := by
        rw [htz]; change (if hi : i.val < T n then cpsZ ⟨i.val, hi⟩ else _) = cpsZ i; rw [dite_eq_left i.isLt]
      refine ⟨a, hm, he, ha, fun _ x m => ?_⟩
      simp_rw [hta', htz']
      dsimp only [cpsA, cpsZ]
      let RestC := Coefficients (hP.eval n) × (Fin (sP.eval n) → Coefficients (hP.eval n)) ×
        (Fin (J n) → Transcript (cAP.eval n)) × (Fin (tCZP.eval n) → Coefficients (hP.eval n))
      let dec0 (i : Fin (checkpointCount (n + HP.eval n))) (rc : RestC) : Option (Coefficients (hP.eval n)) :=
        localDecoder (RingOps.ofBinary (hP.eval n) (I.base.modulus n))
          (D := D n) (W := W n) (hP.eval n) (binAbscissas (hP.eval n) (J n))
          (fun j =>
            let pt := pinnedCurveWithZero (RingOps.ofBinary (hP.eval n) (I.base.modulus n))
              (I.base.embTarget n x (I.base.embAdv n) (I.base.modulus n) m)
              (cpsA0 i) rc.2.1 rc.1 (binAbscissas (hP.eval n) (J n) j)
            I.alg.listOut n pt (rc.2.2.1 j) (I.alg.adv n) (I.base.modulus n)
              (fun q => answerBit (I.alg.ask n pt (rc.2.2.1 j) (I.alg.adv n) (I.base.modulus n) q)))
          rc.2.2.2 rc.1 (cpsZ0 i)
      let badVal (o : Option (Coefficients (hP.eval n))) : Prop :=
        ∃ err, o ≠ some err ∧ quotientValue (I.base.modulus n) err =
          MvPolynomial.eval (fun r => quotientValue (I.base.modulus n)
            (I.base.embTarget n x (I.base.embAdv n) (I.base.modulus n) m r)) (I.base.poly n)
      exact reindex_fin_event (hM_eq n) hTeq (fun u v => decide (Uniform.coeffs u = Uniform.coeffs v))
        dec0 badVal (by convert hok0 x m using 2)
    · obtain ⟨a, hm, he, ha, _, _⟩ := packAdv (fun _ _ _ => 0) (fun _ _ => 0)
      exact ⟨a, hm, he, ha, fun h => (hge h).elim⟩
  choose advFn hadv_spec using hadv_ex
  -- Parameter and unpacker `BitEmit` writers.
  have mkParams : ∀ {A : Type} {src : A → List Bool} {nv : A → Nat} (hn : Counts src nv)
      {av : ∀ z, Transcript (advLenP.eval (nv z))} (ha : Writes src (fun z => List.ofFn (av z))),
      Counts src (fun z => D (nv z)) ∧ Counts src (fun z => J (nv z)) ∧ Counts src (fun z => W (nv z)) ∧
      Counts src (fun z => kT (nv z)) ∧ Counts src (fun z => M (nv z)) ∧
      Writes src (fun z => encField (uMod (nv z) (av z))) ∧
      Writes src (fun z => List.ofFn (uEmbAdv (nv z) (av z))) ∧
      Writes src (fun z => List.ofFn (uAlgAdv (nv z) (av z))) ∧
      Writes src (fun z => List.ofFn (readPair (m := tCapP.eval (nv z) * (sP.eval (nv z) * hP.eval (nv z)))
        (readPair (m := I.alg.advLen.eval (nv z)) (readPair (m := I.base.advLen.eval (nv z)) (uRest1 (nv z) (av z))).2).2).1) ∧
      Writes src (fun z => List.ofFn (readPair (m := tCapP.eval (nv z) * (sP.eval (nv z) * hP.eval (nv z)))
        (readPair (m := I.alg.advLen.eval (nv z)) (readPair (m := I.base.advLen.eval (nv z)) (uRest1 (nv z) (av z))).2).2).2) := by
    intro A src nv hn av ha
    have hs := Counts.eval hn sP; have hh := Counts.eval hn hP; have hd := Counts.eval hn dP
    have hH := Counts.eval hn HP; have hB := Counts.eval hn BP; have hρ := Counts.eval hn ρP
    have h2d := Counts.mul (Counts.constant src 2) hd
    have hD : Counts src (fun z => D (nv z)) :=
      (Writes.branch (Counts.le (Counts.constant src 1) h2d) h2d (Counts.constant src 1)).eq fun z => by
        change (if decide (1 ≤ 2 * dP.eval (nv z)) = true then List.replicate (2 * dP.eval (nv z)) true else List.replicate 1 true) =
          List.replicate (D (nv z)) true
        rw [hD_eq]; dsimp only [l1D, sudanD, dP]
        by_cases h1 : 1 ≤ 2 * I.base.deg.eval (nv z) <;> simp [h1, Nat.max_def]
    have hJ : Counts src (fun z => J (nv z)) :=
      (Counts.mul (Counts.mul (Counts.mul (Counts.constant src 1000000) (Counts.add hB (Counts.constant src 1)))
        (Counts.add hD (Counts.constant src 1))) (Counts.mul hρ hρ)).same fun z => by
          rw [hJ_eq, hD_eq]; simp [l1J, sudanJ, sq, l1D, sudanD, BP, ρP]
    have hW : Counts src (fun z => W (nv z)) :=
      (Counts.div hJ (Counts.mul (Counts.constant src 4) hρ)).same fun z => by
        rw [hW_eq, hJ_eq]; rfl
    have hkT : Counts src (fun z => kT (nv z)) :=
      (Counts.clog (Counts.add (Counts.mul (Counts.constant src 1000) (Counts.add (Counts.add hn hH) (Counts.constant src 1))) (Counts.constant src 1))).same fun z => (hkT_eq (nv z)).symm
    have hM : Counts src (fun z => M (nv z)) :=
      (Counts.mul (Counts.constant src 2) (Counts.mul (Counts.constant src 6)
        (Counts.add (Counts.clog (Counts.add (Counts.mul (Counts.constant src 100) (Counts.add hH (Counts.constant src 1))) (Counts.constant src 1))) (Counts.constant src 2)))).same fun z => (hM_eq (nv z)).symm
    have ha' : Writes src (fun z => List.ofFn (trCast (ha_eq (nv z)) (av z))) :=
      ha.eq fun z => (list_ofFn_trCast (ha_eq (nv z)) (av z)).symm
    have hModW : Writes src (fun z => encField (uMod (nv z) (av z))) :=
      (readPair_fst_writer hh ha').eq fun z => (encField_transcriptToCoeff _).symm
    have hr1 : Writes src (fun z => List.ofFn (uRest1 (nv z) (av z))) := readPair_snd_writer hh ha'
    have hba := Counts.eval hn I.base.advLen; have haa := Counts.eval hn I.alg.advLen
    have htCap := Counts.eval hn tCapP
    have hEmb := readPair_fst_writer hba hr1
    have hr2 := readPair_snd_writer hba hr1
    have hAlg := readPair_fst_writer haa hr2
    have hr3 := readPair_snd_writer haa hr2
    exact ⟨hD, hJ, hW, hkT, hM, hModW, hEmb, hAlg,
      readPair_fst_writer (Counts.mul htCap (Counts.mul hs hh)) hr3,
      readPair_snd_writer (Counts.mul htCap (Counts.mul hs hh)) hr3⟩
  have mkCopy : ∀ {A : Type} {src : A → List Bool} {nv : A → Nat} (hn : Counts src nv)
      (hkT : Counts src (fun z => kT (nv z)))
      {cv : ∀ z, Transcript (oneCoinP.eval (nv z))} (hc : Writes src (fun z => List.ofFn (cv z))),
      Counts src (fun z => (cParts (nv z) (cv z)).1.val) ∧
      Writes src (fun z => encField (cParts (nv z) (cv z)).2.1) ∧
      Writes src (fun z => encFieldVec (cParts (nv z) (cv z)).2.2.1) ∧
      Writes src (fun z => List.ofFn (readPair (m := jCapP.eval (nv z) * cAP.eval (nv z))
        (readPair (m := sP.eval (nv z) * hP.eval (nv z))
          (readPair (m := hP.eval (nv z)) (readPair (m := kTCapP.eval (nv z))
            (trCast (ho_eq (nv z)) (cv z))).2).2).2).1) ∧
      Writes src (fun z => encFieldVec (cParts (nv z) (cv z)).2.2.2.2) := by
    intro A src nv hn hkT cv hc
    have hs := Counts.eval hn sP; have hh := Counts.eval hn hP
    have hkTC := Counts.eval hn kTCapP; have hjC := Counts.eval hn jCapP
    have hcA := Counts.eval hn cAP; have htCap := Counts.eval hn tCapP
    have hc' : Writes src (fun z => List.ofFn (trCast (ho_eq (nv z)) (cv z))) :=
      hc.eq fun z => (list_ofFn_trCast (ho_eq (nv z)) (cv z)).symm
    have hp1a := readPair_fst_writer hkTC hc'
    have hp1b := readPair_snd_writer hkTC hc'
    have hidxBits : Writes src (fun z => List.ofFn fun i : Fin (kT (nv z)) =>
        (readPair (m := kTCapP.eval (nv z)) (trCast (ho_eq (nv z)) (cv z))).1 ⟨i.val, i.isLt.trans_le (hkT_le (nv z))⟩) :=
      (hp1a.take hkT).eq fun z => take_prefix_transcript (hkT_le (nv z)) _
    have hidx := bitsToFin_writer hkT htCap (fun z => hT_le (nv z)) hidxBits
    have hp2a := readPair_fst_writer hh hp1b
    have hp2b := readPair_snd_writer hh hp1b
    have hp3a := readPair_fst_writer (Counts.mul hs hh) hp2b
    have hp3b := readPair_snd_writer (Counts.mul hs hh) hp2b
    have hp4a := readPair_fst_writer (Counts.mul hjC hcA) hp3b
    have hp4b := readPair_snd_writer (Counts.mul hjC hcA) hp3b
    exact ⟨hidx, hp2a.eq fun _ => (encField_transcriptToCoeff _).symm,
      hp3a.eq fun _ => (transcriptToFieldVec_eq _).symm, hp4a,
      hp4b.eq fun _ => (transcriptToFieldVec_eq _).symm⟩
  refine ⟨advLenP, coinsP, slotsP, I.alg.queryCap, I.base.cut, advFn, askFn, ?_, decideFn, ?_, ?_, ?_, ?_⟩
  · intro n x a r slot; dsimp only [askFn]; split_ifs
    · exact I.alg.askLen _ _ _ _ _ _
    · exact Nat.zero_le _
  · -- `askClocked`
    let Dom := Σ n : Nat, Transcript n × Transcript (advLenP.eval n) × Transcript (coinsP.eval n) × Fin (slotsP.eval n)
    let src (z : Dom) := frame (List.ofFn z.2.1) (frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (unary z.2.2.2.2.val)))
    obtain ⟨hx, hr1⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.1)
      (r := fun z => frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (unary z.2.2.2.2.val))) (Writes.input src)
    obtain ⟨ha, hr2⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.1)
      (r := fun z => frame (List.ofFn z.2.2.2.1) (unary z.2.2.2.2.val)) hr1
    obtain ⟨hr, hsl⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.2.1)
      (r := fun z => unary z.2.2.2.2.val) hr2
    have hn : Counts src (fun z => z.1) := hx.length.same fun z => List.length_ofFn
    have hslot := read_unary hsl
    obtain ⟨_, hJ, _, hkT, _, hMod, hEmb, hAlg, hCpAT, _⟩ := mkParams hn ha
    have hs := Counts.eval hn sP; have hh := Counts.eval hn hP; have hqA := Counts.eval hn qAP
    have hjC := Counts.eval hn jCapP; have hmC := Counts.eval hn mCapP
    have h1 := Counts.div hslot hqA; have hq := Counts.mod hslot hqA
    have hmr := Counts.div h1 hjC; have hj := Counts.mod h1 hjC
    have hm := Counts.div hmr hmC
    let hslotEq (z : Dom) := finProdFinEquiv.symm (finCast (hs_eq z.1) z.2.2.2.2)
    have hrC : Writes src (fun z => List.ofFn (trCast (hc_eq z.1) z.2.2.2.1)) :=
      hr.eq fun z => (list_ofFn_trCast (hc_eq z.1) z.2.2.2.1).symm
    have hcopy : Writes src (fun z => List.ofFn (uCopy z.1 z.2.2.2.1 (finProdFinEquiv.symm (hslotEq z).1).1)) :=
      readTable_writer (Counts.eval hn oneCoinP) hrC
        (fun z => (finProdFinEquiv.symm (hslotEq z).1).1)
        (hmr.same fun z => by simp [hslotEq, finProdFinEquiv, Nat.div_div_eq_div_mul])
    obtain ⟨hidx, ht0, hv, hrAT, _⟩ := mkCopy hn hkT hcopy
    have hcpA : Writes src (fun z => encFieldVec (uCpA z.1 z.2.2.1
        ⟨(cParts z.1 (uCopy z.1 z.2.2.2.1 (finProdFinEquiv.symm (hslotEq z).1).1)).1.val,
         (cParts z.1 (uCopy z.1 z.2.2.2.1 (finProdFinEquiv.symm (hslotEq z).1).1)).1.isLt.trans_le (hT_le z.1)⟩)) :=
      (readTable_writer (Counts.mul hs hh) hCpAT _ hidx).eq fun _ => (transcriptToFieldVec_eq _).symm
    have htgt := I.base.embTargetClocked.pull (fun z : Dom => ⟨z.1, z.2.1, uEmbAdv z.1 z.2.2.1, uMod z.1 z.2.2.1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm (hslotEq z).1).1).1⟩)
      (hx.pair (hEmb.pair (hMod.pair (hm.same fun z => by simp [hslotEq, finProdFinEquiv]).unary)))
    have hjv : Counts src (fun z => (finProdFinEquiv.symm (hslotEq z).1).2.val) :=
      hj.same fun z => by simp [hslotEq, finProdFinEquiv]
    refine Writes.decideCases (Counts.lt hjv hJ) ?_ ?_
    · let U := {z : Dom // (finProdFinEquiv.symm (hslotEq z).1).2.val < J z.1}
      let ctxU : BinaryCtx (fun u : U => src u.1) :=
        ⟨fun u => hP.eval u.1.1, fun u => uMod u.1.1 u.1.2.2.1,
          Writes.reindex hh Subtype.val, Writes.reindex hMod Subtype.val⟩
      have hpts := binAbscissas_writer (Writes.reindex hh (Subtype.val : U → Dom))
        (Writes.reindex hJ (Subtype.val : U → Dom))
      have hptJ := encFieldVec_get ctxU hpts (fun u => ⟨(finProdFinEquiv.symm (hslotEq u.1).1).2.val, u.2⟩)
        (Writes.reindex hjv Subtype.val)
      have hpc := pinnedCurveWithZero_writer ctxU (Writes.reindex hs Subtype.val)
        (Writes.reindex htgt Subtype.val) (Writes.reindex hcpA Subtype.val)
        (Writes.reindex hv Subtype.val) (Writes.reindex ht0 Subtype.val) hptJ
      have hrAJ := readTable_writer (Writes.reindex (Counts.eval hn cAP) (Subtype.val : U → Dom))
        (Writes.reindex hrAT (Subtype.val : U → Dom))
        (fun u : U => ⟨(finProdFinEquiv.symm (hslotEq u.1).1).2.val, Nat.lt_of_lt_of_le u.2 (hJ_le u.1.1)⟩)
        (Writes.reindex hjv (Subtype.val : U → Dom))
      have hnu : Counts (fun u : U => src u.1) (fun u => u.1.1) := Writes.reindex hn (Subtype.val : U → Dom)
      have hqu : Counts (fun u : U => src u.1) (fun u => (hslotEq u.1).2.val) :=
        Counts.same (Writes.reindex hq (Subtype.val : U → Dom)) fun u => by simp [hslotEq, finProdFinEquiv]
      refine (I.alg.askClocked.pull (fun u : U => ⟨u.1.1,
          curvePt u.1.1 u.1.2.1 u.1.2.2.1 u.1.2.2.2.1 (finProdFinEquiv.symm (hslotEq u.1).1).1
            ⟨(finProdFinEquiv.symm (hslotEq u.1).1).2.val, u.2⟩,
          (cParts u.1.1 (uCopy u.1.1 u.1.2.2.2.1 (finProdFinEquiv.symm (hslotEq u.1).1).1)).2.2.2.1
            ⟨(finProdFinEquiv.symm (hslotEq u.1).1).2.val, u.2⟩,
          uAlgAdv u.1.1 u.1.2.2.1, uMod u.1.1 u.1.2.2.1, (hslotEq u.1).2⟩)
        (hnu.unary.pair (hpc.pair (hrAJ.pair ((Writes.reindex hAlg (Subtype.val : U → Dom)).pair
          ((Writes.reindex hMod (Subtype.val : U → Dom)).pair hqu.unary)))))).eq fun u => ?_
      dsimp only [askFn]; split_ifs with h
      · rfl
      · exact (h u.2).elim
    · exact (Writes.fixed _ []).eq fun u => by
        dsimp only [askFn]; split_ifs with h
        · exact (u.2 h).elim
        · rfl
  · -- `decideClocked`
    let Dom := Σ n : Nat, Transcript n × Transcript (advLenP.eval n) × Transcript (coinsP.eval n) × Transcript (slotsP.eval n)
    let src (z : Dom) := frame (List.ofFn z.2.1) (frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (List.ofFn z.2.2.2.2)))
    obtain ⟨hx, hr1⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.1)
      (r := fun z => frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (List.ofFn z.2.2.2.2))) (Writes.input src)
    obtain ⟨ha, hr2⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.1)
      (r := fun z => frame (List.ofFn z.2.2.2.1) (List.ofFn z.2.2.2.2)) hr1
    obtain ⟨hr, hans⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.2.1)
      (r := fun z => List.ofFn z.2.2.2.2) hr2
    have hn : Counts src (fun z => z.1) := hx.length.same fun z => List.length_ofFn
    obtain ⟨hD, hJ, hW, hkT, hM, hMod, hEmb, hAlg, hCpAT, hCpZT⟩ := mkParams hn ha
    have hs := Counts.eval hn sP; have hh := Counts.eval hn hP; have hH := Counts.eval hn HP
    have hB := Counts.eval hn BP; have hmC := Counts.eval hn mCapP; have hjC := Counts.eval hn jCapP
    have hqA := Counts.eval hn qAP; have hcA := Counts.eval hn cAP; have htCZ := Counts.eval hn tCZP
    have h1C := Counts.eval hn oneCoinP
    have hrC : Writes src (fun z => List.ofFn (trCast (hc_eq z.1) z.2.2.2.1)) :=
      hr.eq fun z => (list_ofFn_trCast (hc_eq z.1) z.2.2.2.1).symm
    have hansC : Writes src (fun z => List.ofFn (trCast (hs_eq z.1) z.2.2.2.2)) :=
      hans.eq fun z => (list_ofFn_trCast (hs_eq z.1) z.2.2.2.2).symm
    let r1 (z : Dom) := HP.eval z.1
    let r2 (y : Rows r1) := M y.1.1
    let r3 (w : Rows r2) := J w.1.1.1
    let trialFn (z : Dom) (m : Fin (HP.eval z.1)) (rep : Fin (M z.1)) : Option (Coefficients (hP.eval z.1)) :=
      let mr : Fin (HP.eval z.1 * mCapP.eval z.1) := finProdFinEquiv (m, ⟨rep.val, rep.isLt.trans_le (hM_le z.1)⟩)
      let cp := cParts z.1 (uCopy z.1 z.2.2.2.1 mr)
      localDecoder (RingOps.ofBinary (hP.eval z.1) (uMod z.1 z.2.2.1)) (D := D z.1) (W := W z.1) (hP.eval z.1)
        (binAbscissas (hP.eval z.1) (J z.1))
        (fun j => I.alg.listOut z.1 (curvePt z.1 z.2.1 z.2.2.1 z.2.2.2.1 mr j)
          (cp.2.2.2.1 j) (uAlgAdv z.1 z.2.2.1) (uMod z.1 z.2.2.1)
          (fun q => trCast (hs_eq z.1) z.2.2.2.2
            (finProdFinEquiv (finProdFinEquiv (mr, ⟨j.val, j.isLt.trans_le (hJ_le z.1)⟩), q))))
        cp.2.2.2.2 cp.2.1 (uCpZ z.1 z.2.2.1 ⟨cp.1.val, cp.1.isLt.trans_le (hT_le z.1)⟩)
    let valFn (z : Dom) (m : Fin (HP.eval z.1)) : Coefficients (hP.eval z.1) :=
      (majorityOpt (fun u v => decide (Uniform.coeffs u = Uniform.coeffs v)) (trialFn z m)).getD (fun _ => 0)
    have hvals : Writes src (fun z => encFieldVec (valFn z)) := by
      refine Writes.encVec_w hH _ ?_
      have htrials : Writes (rowInput src r1) (fun y => encOptVec (hP.eval y.1.1) encField (trialFn y.1 y.2)) := by
        refine Writes.encVec_w (Counts.row hM r1) _ ?_
        let hn2 := Counts.row (Counts.row hn r1) r2
        let hh2 := Counts.row (Counts.row hh r1) r2
        let hs2 := Counts.row (Counts.row hs r1) r2
        let hJ2 := Counts.row (Counts.row hJ r1) r2
        let hB2 := Counts.row (Counts.row hB r1) r2
        let ctx2 : BinaryCtx (rowInput (rowInput src r1) r2) :=
          ⟨fun w => hP.eval w.1.1.1, fun w => uMod w.1.1.1 w.1.1.2.2.1, hh2, (hMod.row r1).row r2⟩
        let mrOf (w : Rows r2) : Fin (HP.eval w.1.1.1 * mCapP.eval w.1.1.1) :=
          finProdFinEquiv (w.1.2, ⟨w.2.val, w.2.isLt.trans_le (hM_le w.1.1.1)⟩)
        have hmrC := Counts.add (Counts.mul (Counts.row (Counts.column src r1) r2) (Counts.row (Counts.row hmC r1) r2))
          (Counts.column (rowInput src r1) r2)
        have hcopy2 : Writes (rowInput (rowInput src r1) r2) (fun w => List.ofFn (uCopy w.1.1.1 w.1.1.2.2.2.1 (mrOf w))) :=
          readTable_writer (Counts.row (Counts.row h1C r1) r2) ((hrC.row r1).row r2) mrOf
            (hmrC.same fun w => by simp [mrOf, finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
        obtain ⟨hidx2, ht02, hv2, hrAT2, hrCZ2⟩ := mkCopy hn2 (Counts.row (Counts.row hkT r1) r2) hcopy2
        have hcpA2 : Writes (rowInput (rowInput src r1) r2) (fun w => encFieldVec (uCpA w.1.1.1 w.1.1.2.2.1
            ⟨(cParts w.1.1.1 (uCopy w.1.1.1 w.1.1.2.2.2.1 (mrOf w))).1.val,
             (cParts w.1.1.1 (uCopy w.1.1.1 w.1.1.2.2.2.1 (mrOf w))).1.isLt.trans_le (hT_le w.1.1.1)⟩)) :=
          (readTable_writer (Counts.mul hs2 hh2) ((hCpAT.row r1).row r2) _ hidx2).eq fun _ => (transcriptToFieldVec_eq _).symm
        have hcpZ2 : Writes (rowInput (rowInput src r1) r2) (fun w => encField (uCpZ w.1.1.1 w.1.1.2.2.1
            ⟨(cParts w.1.1.1 (uCopy w.1.1.1 w.1.1.2.2.2.1 (mrOf w))).1.val,
             (cParts w.1.1.1 (uCopy w.1.1.1 w.1.1.2.2.2.1 (mrOf w))).1.isLt.trans_le (hT_le w.1.1.1)⟩)) :=
          (readTable_writer hh2 ((hCpZT.row r1).row r2) _ hidx2).eq fun _ => (encField_transcriptToCoeff _).symm
        have hpts2 := binAbscissas_writer hh2 hJ2
        have htgt2 : Writes (rowInput (rowInput src r1) r2) (fun w => encFieldVec
            (I.base.embTarget w.1.1.1 w.1.1.2.1 (uEmbAdv w.1.1.1 w.1.1.2.2.1) (uMod w.1.1.1 w.1.1.2.2.1) (finProdFinEquiv.symm (mrOf w)).1)) :=
          (I.base.embTargetClocked.pull (fun w : Rows r2 => ⟨w.1.1.1, w.1.1.2.1, uEmbAdv w.1.1.1 w.1.1.2.2.1, uMod w.1.1.1 w.1.1.2.2.1, w.1.2⟩)
            (((hx.row r1).row r2).pair (((hEmb.row r1).row r2).pair (((hMod.row r1).row r2).pair (Counts.row (Counts.column src r1) r2).unary)))).eq fun w => by
              simp only [mrOf, Equiv.symm_apply_apply]
        have hlists : Writes (rowInput (rowInput src r1) r2) (fun w => encOptFieldMat fun j : Fin (J w.1.1.1) =>
            I.alg.listOut w.1.1.1 (curvePt w.1.1.1 w.1.1.2.1 w.1.1.2.2.1 w.1.1.2.2.2.1 (mrOf w) j)
              ((cParts w.1.1.1 (uCopy w.1.1.1 w.1.1.2.2.2.1 (mrOf w))).2.2.2.1 j)
              (uAlgAdv w.1.1.1 w.1.1.2.2.1) (uMod w.1.1.1 w.1.1.2.2.1)
              (fun q => trCast (hs_eq w.1.1.1) w.1.1.2.2.2.2
                (finProdFinEquiv (finProdFinEquiv (mrOf w, ⟨j.val, j.isLt.trans_le (hJ_le w.1.1.1)⟩), q)))) := by
          refine Writes.encVec_w hJ2 _ ?_
          let ctx3 := ctx2.row r3
          have hptJ3 := encFieldVec_get ctx3 (hpts2.row r3) (fun u => u.2) (Counts.column _ r3)
          have hpc3 := pinnedCurveWithZero_writer ctx3 (Counts.row hs2 r3)
            (htgt2.row r3) (hcpA2.row r3) (hv2.row r3) (ht02.row r3) hptJ3
          have hrAJ3 := readTable_writer (Counts.row (Counts.row (Counts.row hcA r1) r2) r3)
            (hrAT2.row r3) (fun u => ⟨u.2.val, u.2.isLt.trans_le (hJ_le u.1.1.1.1)⟩) (Counts.column _ r3)
          have hjIdx3 := Counts.add (Counts.mul (Counts.row hmrC r3) (Counts.row (Counts.row (Counts.row hjC r1) r2) r3))
            (Counts.column _ r3)
          have hans3 := readTable_writer (Counts.row (Counts.row (Counts.row hqA r1) r2) r3)
            (((hansC.row r1).row r2).row r3)
            (fun u => finProdFinEquiv (mrOf u.1, ⟨u.2.val, u.2.isLt.trans_le (hJ_le u.1.1.1.1)⟩))
            (hjIdx3.same fun u => by simp [mrOf, finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
          exact (I.alg.listOutClocked.pull (fun u : Rows r3 => ⟨u.1.1.1.1,
              curvePt u.1.1.1.1 u.1.1.1.2.1 u.1.1.1.2.2.1 u.1.1.1.2.2.2.1 (mrOf u.1) u.2,
              (cParts u.1.1.1.1 (uCopy u.1.1.1.1 u.1.1.1.2.2.2.1 (mrOf u.1))).2.2.2.1 u.2,
              uAlgAdv u.1.1.1.1 u.1.1.1.2.2.1, uMod u.1.1.1.1 u.1.1.1.2.2.1,
              fun q => trCast (hs_eq u.1.1.1.1) u.1.1.1.2.2.2.2
                (finProdFinEquiv (finProdFinEquiv (mrOf u.1, ⟨u.2.val, u.2.isLt.trans_le (hJ_le u.1.1.1.1)⟩), q))⟩)
            ((Counts.row hn2 r3).unary.pair (hpc3.pair (hrAJ3.pair ((((hAlg.row r1).row r2).row r3).pair
              ((((hMod.row r1).row r2).row r3).pair hans3)))))).eq fun _ => rfl
        exact localDecoder_writer ctx2 hJ2 hB2 (Counts.row (Counts.row hD r1) r2)
          (Counts.row (Counts.row hW r1) r2) (Counts.row (Counts.row htCZ r1) r2)
          hpts2 hlists hrCZ2 ht02 hcpZ2
      exact encOpt_getD_w (fun _ => encField) (fun _ _ => 0) (fun _ => encField_zero_eq _)
        (majorityOpt_field_writer (Counts.row hh r1) (Counts.row hM r1) htrials)
    exact I.base.embCombineClocked.pull (fun z : Dom => ⟨z.1, z.2.1, uEmbAdv z.1 z.2.2.1, uMod z.1 z.2.2.1, valFn z⟩)
      (hx.pair (hEmb.pair (hMod.pair hvals)))
  · -- `marginal`
    intro n hge x y slot
    have ⟨hm_eq, _, _, _⟩ := hadv_spec n
    let p1 := finProdFinEquiv.symm (finCast (hs_eq n) slot)
    let p2 := finProdFinEquiv.symm p1.1
    by_cases hj : p2.2.val < J n
    · have hslot_eq (z : Transcript n) (r : Transcript (coinsP.eval n)) :
          askFn n z (advFn n) r slot = I.alg.ask n
            (curvePt n z (advFn n) r p2.1 ⟨p2.2.val, hj⟩)
            ((cParts n (uCopy n r p2.1)).2.2.2.1 ⟨p2.2.val, hj⟩)
            (uAlgAdv n (advFn n)) (uMod n (advFn n)) p1.2 := by
        dsimp only [askFn]; exact dite_eq_left hj
      simp_rw [hslot_eq]
      have hJ1 : J n + 1 ≤ 2 ^ hP.eval n := by
        dsimp only [hP]; rw [hJ_eq]; have := I.fieldLarge n hge; have := Nat.two_pow_pos (I.base.fieldBits.eval n)
        dsimp only [l1J, l1D] at *; omega
      have : Fact (Irreducible (monicCandidate (hP.eval n) (I.base.modulus n))) := ⟨I.base.irred n hge⟩
      have hpt_nz := (binAbscissas_inj_nz (I.base.modulus n) hJ1).2 ⟨p2.2.val, hj⟩
      let eCoins1 : Transcript (coinsP.eval n) ≃ (Fin (HP.eval n * mCapP.eval n) → Transcript (oneCoinP.eval n)) :=
        (trCastEquiv (hc_eq n)).trans (readTableEquiv _ _)
      let eOne : Transcript (oneCoinP.eval n) ≃ (Coefficients (hP.eval n) × (Fin (sP.eval n) → Coefficients (hP.eval n))) ×
          (Transcript (kTCapP.eval n) × (Transcript (jCapP.eval n * cAP.eval n) × Transcript (tCZP.eval n * hP.eval n))) :=
        (trCastEquiv (ho_eq n)).trans
        ((readPairEquiv _ _).trans
        ((Equiv.prodCongr (Equiv.refl _)
          ((readPairEquiv _ _).trans
          (Equiv.prodCongr (coeffEquiv _)
            ((readPairEquiv _ _).trans
            (Equiv.prodCongr (transcriptToFieldVecEquiv _ _) (readPairEquiv _ _)))))).trans
        { toFun := fun ⟨b1, ⟨t0, ⟨v, b45⟩⟩⟩ => ((t0, v), (b1, b45))
          invFun := fun ⟨(t0, v), (b1, b45)⟩ => ⟨b1, ⟨t0, ⟨v, b45⟩⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }))
      let eAll := (eCoins1.trans (piSplitAt p2.1)).trans
        ((Equiv.prodCongr eOne (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
      have hrew (z : Transcript n) :
          eventCount (Transcript (coinsP.eval n)) (fun r => answerBit (I.alg.ask n
            (curvePt n z (advFn n) r p2.1 ⟨p2.2.val, hj⟩)
            ((cParts n (uCopy n r p2.1)).2.2.2.1 ⟨p2.2.val, hj⟩)
            (uAlgAdv n (advFn n)) (uMod n (advFn n)) p1.2) = true) =
          ∑ rest : (Transcript (kTCapP.eval n) × (Transcript (jCapP.eval n * cAP.eval n) × Transcript (tCZP.eval n * hP.eval n))) ×
              ({i : Fin (HP.eval n * mCapP.eval n) // i ≠ p2.1} → Transcript (oneCoinP.eval n)),
            eventCount (Coefficients (hP.eval n) × (Fin (sP.eval n) → Coefficients (hP.eval n)))
            (fun tv => answerBit (I.alg.ask n
              (pinnedCurveWithZero (RingOps.ofBinary (hP.eval n) (I.base.modulus n))
                (I.base.embTarget n z (uEmbAdv n (advFn n)) (I.base.modulus n) (finProdFinEquiv.symm p2.1).1)
                (uCpA n (advFn n) ⟨(bitsToFin (fun i : Fin (kT n) => rest.1.1 ⟨i.val, i.isLt.trans_le (hkT_le n)⟩)).val,
                  (bitsToFin (fun i : Fin (kT n) => rest.1.1 ⟨i.val, i.isLt.trans_le (hkT_le n)⟩)).isLt.trans_le (hT_le n)⟩)
                tv.2 tv.1 (binAbscissas (hP.eval n) (J n) ⟨p2.2.val, hj⟩))
              (AdaptiveSATBlocks.readTable rest.1.2.1 ⟨p2.2.val, hj.trans_le (hJ_le n)⟩)
              (uAlgAdv n (advFn n)) (I.base.modulus n) p1.2) = true) := by
        rw [← eventCount_prod_sum, ← eventCount_congr_equiv eAll]
        refine congrArg (eventCount _) (funext fun r => propext ?_)
        have heq_r : (eAll r).1 = ((cParts n (uCopy n r p2.1)).2.1, (cParts n (uCopy n r p2.1)).2.2.1) := rfl
        have hr1 : (eAll r).2.1.1 = (readPair (m := kTCapP.eval n) (trCast (ho_eq n) (uCopy n r p2.1))).1 := rfl
        have hr2 : (eAll r).2.1.2.1 = (readPair (m := jCapP.eval n * cAP.eval n)
            (readPair (m := sP.eval n * hP.eval n) (readPair (m := hP.eval n)
              (readPair (m := kTCapP.eval n) (trCast (ho_eq n) (uCopy n r p2.1))).2).2).2).1 := rfl
        simp only [heq_r, hr1, hr2, curvePt, cParts, hm_eq]
      rw [hrew x, hrew y]
      refine Finset.sum_congr rfl fun rest _ =>
        l1_marginal_core (I.base.posBits n hge) (I.base.modulus n) (I.base.irred n hge) _ _ _ _ hpt_nz
          (fun pt => answerBit (I.alg.ask n pt
            (AdaptiveSATBlocks.readTable rest.1.2.1 ⟨p2.2.val, hj.trans_le (hJ_le n)⟩)
            (uAlgAdv n (advFn n)) (I.base.modulus n) p1.2) = true)
    · have hslot_eq (z : Transcript n) (r : Transcript (coinsP.eval n)) :
          askFn n z (advFn n) r slot = [] := by
        dsimp only [askFn]; exact dite_eq_right hj
      simp_rw [hslot_eq]
  · -- `accurate`
    intro n hge x
    obtain ⟨hm_eq, he_eq, ha_eq', hok⟩ := hadv_spec n
    let RawCoin := Fin (T n) × Coefficients (hP.eval n) × (Fin (sP.eval n) → Coefficients (hP.eval n)) ×
      (Fin (J n) → Transcript (cAP.eval n)) × (Fin (tCZP.eval n) → Coefficients (hP.eval n))
    let eOne : Transcript (oneCoinP.eval n) ≃ RawCoin ×
        (Transcript (kTCapP.eval n - kT n) × (Fin (jCapP.eval n - J n) → Transcript (cAP.eval n))) :=
      (trCastEquiv (ho_eq n)).trans
      ((readPairEquiv _ _).trans
      ((Equiv.prodCongr (finPrefixEquiv (hkT_le n) |>.trans (Equiv.prodCongr (bitsToFinEquiv (kT n)) (Equiv.refl _)))
        ((readPairEquiv _ _).trans
        (Equiv.prodCongr (coeffEquiv _)
          ((readPairEquiv _ _).trans
          (Equiv.prodCongr (transcriptToFieldVecEquiv _ _)
            ((readPairEquiv _ _).trans
            (Equiv.prodCongr ((readTableEquiv _ _).trans (finPrefixEquiv (hJ_le n)))
              (transcriptToFieldVecEquiv _ _)))))))).trans
      { toFun := fun ⟨⟨i, r1⟩, ⟨t0, ⟨v, ⟨⟨rA, r2⟩, rCZ⟩⟩⟩⟩ => ((i, t0, v, rA, rCZ), (r1, r2))
        invFun := fun ⟨(i, t0, v, rA, rCZ), (r1, r2)⟩ => ⟨⟨i, r1⟩, ⟨t0, ⟨v, ⟨⟨rA, r2⟩, rCZ⟩⟩⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }))
    let eCoins : Transcript (coinsP.eval n) ≃
        (Fin (HP.eval n) → Fin (mCapP.eval n) → Transcript (oneCoinP.eval n)) :=
      ((trCastEquiv (hc_eq n)).trans (readTableEquiv _ _)).trans
        ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _))
    let decM (m : Fin (HP.eval n)) (rc : RawCoin) :=
      localDecoder (RingOps.ofBinary (hP.eval n) (I.base.modulus n))
        (D := D n) (W := W n) (hP.eval n) (binAbscissas (hP.eval n) (J n))
        (fun j =>
          let pt := pinnedCurveWithZero (RingOps.ofBinary (hP.eval n) (I.base.modulus n))
            (I.base.embTarget n x (I.base.embAdv n) (I.base.modulus n) m)
            (uCpA n (advFn n) ⟨rc.1.val, rc.1.isLt.trans_le (hT_le n)⟩) rc.2.2.1 rc.2.1
            (binAbscissas (hP.eval n) (J n) j)
          I.alg.listOut n pt (rc.2.2.2.1 j) (I.alg.adv n) (I.base.modulus n)
            (fun q => answerBit (I.alg.ask n pt (rc.2.2.2.1 j) (I.alg.adv n) (I.base.modulus n) q)))
        rc.2.2.2.2 rc.2.1 (uCpZ n (advFn n) ⟨rc.1.val, rc.1.isLt.trans_le (hT_le n)⟩)
    let badM (m : Fin (HP.eval n)) (rs : Fin (M n) → RawCoin) : Prop :=
      ∃ err, majorityOpt (fun u v => decide (Uniform.coeffs u = Uniform.coeffs v)) (fun r => decM m (rs r)) ≠
        some err ∧ quotientValue (I.base.modulus n) err =
          MvPolynomial.eval (fun r => quotientValue (I.base.modulus n)
            (I.base.embTarget n x (I.base.embAdv n) (I.base.modulus n) m r)) (I.base.poly n)
    have hbadM_r (m : Fin (HP.eval n)) :
        100 * (HP.eval n + 1) * eventCount (Transcript (coinsP.eval n))
            (fun r => badM m (fun rep : Fin (M n) => (eOne (eCoins r m ⟨rep.val, rep.isLt.trans_le (hM_le n)⟩)).1)) ≤
          Fintype.card (Transcript (coinsP.eval n)) := by
      classical
      let eSplit := ((eCoins.trans (piSplitAt m)).trans
        (Equiv.prodCongr (finPrefixEquiv (hM_le n) |>.trans
          (Equiv.prodCongr ((Equiv.piCongrRight fun _ => eOne).trans (Equiv.arrowProdEquivProdArrow _ _ _)) (Equiv.refl _)))
          (Equiv.refl _))).trans
        ((Equiv.prodCongr (Equiv.prodAssoc _ _ _) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
      have : Fintype RawCoin := by dsimp only [RawCoin]; infer_instance
      have h1 := eventCount_fst_equiv eSplit (badM m)
      have h2 := @Fintype.card_congr _ _ inferInstance (instFintypeProd _ _) eSplit
      rw [Fintype.card_prod] at h2
      change 100 * (HP.eval n + 1) * eventCount (Transcript (coinsP.eval n)) (fun a => badM m (eSplit a).1) ≤ _
      rw [h2, h1, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by convert hok hge x m)
    have hfail : 100 * eventCount (Transcript (coinsP.eval n))
        (fun r => decideFn n x (advFn n) r (fun j => answerBit (askFn n x (advFn n) r j)) ≠
          characteristic L (List.ofFn x)) ≤ Fintype.card (Transcript (coinsP.eval n)) := by
      have : Fact (Irreducible (monicCandidate (hP.eval n) (I.base.modulus n))) := ⟨I.base.irred n hge⟩
      obtain ⟨eF, _, hmapF, _⟩ := quotient_coordinates_exist (I.base.modulus n)
      have hsub : eventCount (Transcript (coinsP.eval n))
          (fun r => decideFn n x (advFn n) r (fun j => answerBit (askFn n x (advFn n) r j)) ≠
            characteristic L (List.ofFn x)) ≤
          ∑ m : Fin (HP.eval n), eventCount (Transcript (coinsP.eval n))
            (fun r => badM m (fun rep : Fin (M n) => (eOne (eCoins r m ⟨rep.val, rep.isLt.trans_le (hM_le n)⟩)).1)) := by
        refine (eventCount_mono ?_).trans (eventCount_exists_fin_le _)
        intro r hne
        by_contra hall
        push Not at hall
        apply hne
        dsimp only [decideFn]
        rw [hm_eq, he_eq, I.base.embCorrect n hge x]
        intro m
        let err := eF.symm (MvPolynomial.eval (fun k => quotientValue (I.base.modulus n)
          (I.base.embTarget n x (I.base.embAdv n) (I.base.modulus n) m k)) (I.base.poly n))
        have herr : quotientValue (I.base.modulus n) err =
            MvPolynomial.eval (fun k => quotientValue (I.base.modulus n)
              (I.base.embTarget n x (I.base.embAdv n) (I.base.modulus n) m k)) (I.base.poly n) := by
          rw [← hmapF, eF.apply_symm_apply]
        have hmaj : majorityOpt (fun u v => decide (Uniform.coeffs u = Uniform.coeffs v))
            (fun rep : Fin (M n) => decM m (eOne (eCoins r m ⟨rep.val, rep.isLt.trans_le (hM_le n)⟩)).1) = some err :=
          not_ne_iff.mp fun h => hall m ⟨err, h, herr⟩
        have hfn_eq : (fun rep : Fin (M n) =>
            let repC : Fin (mCapP.eval n) := ⟨rep.val, rep.isLt.trans_le (hM_le n)⟩
            let mr : Fin (HP.eval n * mCapP.eval n) := finProdFinEquiv (m, repC)
            let cp := cParts n (uCopy n r mr)
            localDecoder (RingOps.ofBinary (hP.eval n) (I.base.modulus n)) (D := D n) (W := W n) (hP.eval n)
              (binAbscissas (hP.eval n) (J n))
              (fun j => I.alg.listOut n (curvePt n x (advFn n) r mr j)
                (cp.2.2.2.1 j) (uAlgAdv n (advFn n)) (I.base.modulus n)
                (fun q => trCast (hs_eq n) (fun slot => answerBit (askFn n x (advFn n) r slot))
                  (finProdFinEquiv (finProdFinEquiv (mr, ⟨j.val, j.isLt.trans_le (hJ_le n)⟩), q))))
              cp.2.2.2.2 cp.2.1 (uCpZ n (advFn n) ⟨cp.1.val, cp.1.isLt.trans_le (hT_le n)⟩)) =
            (fun rep : Fin (M n) => decM m (eOne (eCoins r m ⟨rep.val, rep.isLt.trans_le (hM_le n)⟩)).1) := by
          funext rep
          have hcp_eq : (eOne (eCoins r m ⟨rep.val, rep.isLt.trans_le (hM_le n)⟩)).1 =
              cParts n (uCopy n r (finProdFinEquiv (m, ⟨rep.val, rep.isLt.trans_le (hM_le n)⟩))) := rfl
          have hslot_ans (j : Fin (J n)) (q : Fin (qAP.eval n)) :
              trCast (hs_eq n) (fun slot => answerBit (askFn n x (advFn n) r slot))
                (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (m, ⟨rep.val, rep.isLt.trans_le (hM_le n)⟩), ⟨j.val, j.isLt.trans_le (hJ_le n)⟩), q)) =
              answerBit (I.alg.ask n (curvePt n x (advFn n) r (finProdFinEquiv (m, ⟨rep.val, rep.isLt.trans_le (hM_le n)⟩)) j)
                ((cParts n (uCopy n r (finProdFinEquiv (m, ⟨rep.val, rep.isLt.trans_le (hM_le n)⟩)))).2.2.2.1 j)
                (I.alg.adv n) (I.base.modulus n) q) := by
            dsimp only [askFn, trCast, finCast]
            simp only [Fin.eta, Equiv.symm_apply_apply, j.isLt, ↓reduceDIte, ha_eq', hm_eq]
          dsimp only [decM]
          simp only [hcp_eq, hslot_ans, ha_eq', curvePt, Equiv.symm_apply_apply, he_eq, hm_eq]
        rw [hfn_eq, hmaj, Option.getD_some, herr]
      let errEv (r : Transcript (coinsP.eval n)) : Prop :=
        decideFn n x (advFn n) r (fun j => answerBit (askFn n x (advFn n) r j)) ≠ characteristic L (List.ofFn x)
      have htot : 100 * (HP.eval n + 1) * eventCount (Transcript (coinsP.eval n)) errEv ≤
          HP.eval n * Fintype.card (Transcript (coinsP.eval n)) :=
        (Nat.mul_le_mul_left _ hsub).trans (by
          rw [Finset.mul_sum]
          exact (Finset.sum_le_sum fun m _ => hbadM_r m).trans (by simp))
      have htot2 : (HP.eval n + 1) * (100 * eventCount (Transcript (coinsP.eval n)) errEv) ≤
          (HP.eval n + 1) * Fintype.card (Transcript (coinsP.eval n)) := by
        have h1 : 100 * (HP.eval n + 1) = (HP.eval n + 1) * 100 := Nat.mul_comm _ _
        rw [← Nat.mul_assoc, ← h1]
        exact htot.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      exact Nat.le_of_mul_le_mul_left htot2 (Nat.succ_pos _)
    have hcpos : (0 : ℝ) < Fintype.card (Transcript (coinsP.eval n)) := Nat.cast_pos.mpr Fintype.card_pos
    unfold uniformMean uniformPrior
    rw [← Finset.mul_sum, inv_mul_eq_div, le_div_iff₀ hcpos]
    have hsum : (∑ r : Transcript (coinsP.eval n), boundedScore
          (fun u => characteristic L (List.ofFn u))
          (fun u r j => answerBit (askFn n u (advFn n) r j))
          (fun u r ans => decideFn n u (advFn n) r ans) x r) =
        (Fintype.card (Transcript (coinsP.eval n)) : ℝ) -
          (eventCount (Transcript (coinsP.eval n)) (fun r =>
            decideFn n x (advFn n) r (fun j => answerBit (askFn n x (advFn n) r j)) ≠
              characteristic L (List.ofFn x)) : ℝ) := by
      classical
      simp only [eventCount, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, ← Finset.card_univ, Finset.card_eq_sum_ones,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : decideFn n x (advFn n) r (fun j => answerBit (askFn n x (advFn n) r j)) =
          characteristic L (List.ofFn x) <;> simp [boundedScore, h]
    rw [hsum]
    have hfr : (100 : ℝ) * (eventCount (Transcript (coinsP.eval n)) (fun r =>
        decideFn n x (advFn n) r (fun j => answerBit (askFn n x (advFn n) r j)) ≠
          characteristic L (List.ofFn x)) : ℝ) ≤
        Fintype.card (Transcript (coinsP.eval n)) := by exact_mod_cast hfail
    linarith

/-- Uniform compilation of the L1 weak-list self-correction decoder into an
advised single-batch SAT-oracle reduction with input-independent query marginals. -/
noncomputable def l1_single_batch {L : List Bool → Prop} (I : WeakListInterface L) :
    AdvisedSingleBatch L := by
  let dCapP : Polynomial Nat := C 2 * I.base.deg + 1
  let jCapP : Polynomial Nat := C 1000000 * (I.alg.listSize + 1) * (dCapP + 1) * I.alg.rhoInv ^ 2
  let tCZP : Polynomial Nat := C 10000 * (dCapP + 1) * (jCapP + 1) ^ 2 + 1
  let kTCapP : Polynomial Nat := C 1000 * (X + I.base.targets + 1) + 1
  let tCapP : Polynomial Nat := C 2 * kTCapP
  let mCapP : Polynomial Nat := C 12 * (C 100 * (I.base.targets + 1) + 3)
  let D (n : Nat) := l1D (I.base.deg.eval n)
  let J (n : Nat) := l1J (I.alg.listSize.eval n) (I.base.deg.eval n) (I.alg.rhoInv.eval n)
  let W (n : Nat) := l1W (I.alg.listSize.eval n) (I.base.deg.eval n) (I.alg.rhoInv.eval n)
  have hD_le (n : Nat) : D n ≤ dCapP.eval n := by simp [D, l1D, sudanD, dCapP]
  have hJ_le (n : Nat) : J n ≤ jCapP.eval n := by
    simp only [J, l1J, sudanJ, jCapP, eval_mul, eval_C, eval_add, eval_one, eval_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hD_le n) 1))
  refine l1_single_batch_of_caps I dCapP jCapP tCZP kTCapP tCapP mCapP D J W
    (fun n => checkpointLog (n + I.base.targets.eval n))
    (fun n => majorityReps (I.base.targets.eval n))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hD_le hJ_le
    (fun n => by simpa [checkpointLog, kTCapP] using clog_two_le (1000 * (n + I.base.targets.eval n + 1) + 1))
    (fun n => by simpa [checkpointLog, tCapP, kTCapP] using two_pow_clog_le (u := 1000 * (n + I.base.targets.eval n + 1) + 1) (by omega))
    (fun n => by
      have hcl := clog_two_le (100 * (I.base.targets.eval n + 1) + 1)
      have hM_eq : majorityReps (I.base.targets.eval n) = 12 * (Nat.clog 2 (100 * (I.base.targets.eval n + 1) + 1) + 2) := by
        simp [majorityReps, majorityHalf]; ring
      have hc_eq : mCapP.eval n = 12 * (100 * (I.base.targets.eval n + 1) + 3) := by simp [mCapP]
      omega)
    (fun n => by
      have hWD : W n / D n ≤ jCapP.eval n + 1 :=
        (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans ((hJ_le n).trans (Nat.le_succ _)))
      have h1 : (D n + 1) * (W n / D n) ^ 2 ≤ (dCapP.eval n + 1) * (jCapP.eval n + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.add_le_add_right (hD_le n) 1) (Nat.pow_le_pow_left hWD 2)
      have h2 := clog_two_le (10000 * ((D n + 1) * (W n / D n) ^ 2) + 1)
      have h3 : 10000 * ((D n + 1) * (W n / D n) ^ 2) + 1 ≤
          10000 * ((dCapP.eval n + 1) * (jCapP.eval n + 1) ^ 2) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 10000 h1) 1
      have hev : tCZP.eval n = 10000 * (dCapP.eval n + 1) * (jCapP.eval n + 1) ^ 2 + 1 := by
        simp only [tCZP, eval_add, eval_mul, eval_C, eval_one, eval_pow]
      rw [czRounds, hev, Nat.mul_assoc 10000]; exact h2.trans h3)

/-- **Theorem L1 (`§A.1`)**: Any language admitting a weak-list self-correction
interface over binary extension fields `𝔽_{2^h}` belongs to `NP/poly ∩ coNP/poly`
(`TwoSidedAdvice L`). -/
theorem l1_two_sided_advice {L : List Bool → Prop} (I : WeakListInterface L) :
    TwoSidedAdvice L :=
  feigenbaum_fortnow_two_sided_advice (l1_single_batch I)

/-! ### Part 3: Relativized Lautemann (`BPP^O ⊆ Σ₂^{p, O}`) and L1 collapse corollaries -/

private theorem loop_timed_rel (P : Tester) (R : PrefixSearch.Task) (H : Generator)
    (O : List Bool → Bool)
    (hp : ∀ (q : List Bool) (t : Transcript (P.coins.eval q.length)),
      BitOracleRepeat.DecidesOn P.machine O (beforeInput q t) (P.time.eval q.length) (P.out q t)) :
    ∃ (B : Machine) (time : Polynomial Nat), ∀ w (t : Transcript (P.coins.eval (R.size w))),
      Returns B O (beforeInput w t) (H.generate (Loop.output P R w t)) (time.eval w.length) := by
  obtain ⟨g, hg⟩ := Loop.prepare_writer P R
  let M := Loop.joined g (Loop.machine P.machine)
  let outSz := Loop.reqSize R + 1 + Loop.reqSize R
  let T := Loop.combined P R g + H.clock.comp outSz + 2 * outSz + 4
  have hcall (w : List Bool) (t : Transcript (P.coins.eval (R.size w)))
      (k : Nat) (s : List Bool) (e : k + 1 + s.length = R.width w) :
      BitOracleRepeat.DecidesOn P.machine O (Loop.header R w ++ (unary k ++ (s ++ List.ofFn t)))
        (P.time.eval (R.size w)) (P.oracle (n := R.size w) t (PrefixSearch.Task.request w k s)) := by
    have len : (PrefixSearch.Task.request w k s).length = R.size w := by
      simp only [PrefixSearch.Task.request, frame, List.length_append, unary_length, PrefixSearch.Task.size, e]
    have raw : beforeInput (PrefixSearch.Task.request w k s) t =
        Loop.header R w ++ (unary k ++ (s ++ List.ofFn t)) := by
      unfold beforeInput frame; rw [len]
      simp only [PrefixSearch.Task.request, frame, Loop.header, List.append_assoc]
    rw [← raw]
    have hq_call : ∀ (q : List Bool) {n : Nat} (eq : q.length = n) (u : Transcript (P.coins.eval n)),
        BitOracleRepeat.DecidesOn P.machine O (beforeInput q u) (P.time.eval n) (P.oracle (n := n) u q) := by
      intro q n eq u; subst eq; unfold Tester.oracle; rw [dite_eq_left rfl]; exact hp q u
    exact hq_call _ len t
  have hgrow (w : List Bool) (t : Transcript (P.coins.eval (R.size w))) :
      ∀ (k : Nat) (s : List Bool), k + s.length = R.width w →
        Loop.Runs P.machine O (Loop.ready P.machine (List.ofFn t) (Loop.header R w) k s)
          (Loop.ready P.machine (List.ofFn t) (Loop.header R w) 0
            ((PrefixSearch.Task.grow w k s).eval (P.oracle (n := R.size w) t)))
          (k * Loop.passTime P.machine (Loop.header R w).length (R.width w) (List.ofFn t).length (P.time.eval (R.size w))) := by
    intro k; induction k with
    | zero => intro s _; simp only [Nat.zero_mul]; exact Loop.refl P.machine O _
    | succ k ih =>
      intro s e
      have first := Loop.pass P.machine O (List.ofFn t) (Loop.header R w) k s _
        (P.oracle (n := R.size w) t (PrefixSearch.Task.request w k s)) (hcall w t k s e)
      rw [e] at first
      have rest := ih ((!P.oracle (n := R.size w) t (PrefixSearch.Task.request w k s)) :: s) (by simp; omega)
      simp only [Nat.succ_mul, Nat.add_comm (k * _)]
      exact BitOracleReplace.Segment.join first rest
  refine ⟨BitOracleSequence.sequence M (AdaptiveBit.ordinary H), T, fun w t => ?_⟩
  let a : Loop.Inputs P R := ⟨w, t⟩
  have hloop : BitOracleSequence.Clean (Loop.machine P.machine) O (Loop.formatted P R a)
      (Loop.output P R w t) (Loop.time P R w) := by
    let src := List.ofFn t; let f := Loop.header R w; let c := Loop.candidate P R w t
    have seq := BitOracleReplace.Segment.join
      (BitOracleReplace.Segment.join (Loop.prepare P.machine O f src (R.width w)) (hgrow w t (R.width w) [] rfl))
      (Loop.finish P.machine O f src c)
    have len : c.length = R.width w := (R.tree_size w _).1
    have tape : src.length = P.coins.eval (R.size w) := List.length_ofFn
    have eq : Loop.done P.machine [] (f ++ c) =
        haltList (Loop.machine P.machine).base ((Loop.output P R w t).map (Loop.machine P.machine).outputAlphabet.symm) := by
      let := P.machine.base.kDecidableEq
      change _ = haltList (Loop.machine P.machine).base ((f ++ c).map id)
      rw [List.map_id_fun]; refine congrArg (Turing.TM2.Cfg.mk _ _) ?_
      funext j; rcases j with j | j
      · by_cases e : j = P.machine.base.k₀
        · subst e
          exact (BitMachineCompose.init_at P.machine.base []).trans
            (BitMachineCompose.halt_else (Loop.machine P.machine).base (f ++ c) (k := .inl _) (by intro h; cases h)).symm
        · exact (BitMachineCompose.init_else _ _ e).trans (BitMachineCompose.halt_else (Loop.machine P.machine).base (f ++ c) (k := .inl j) (by intro h; cases h)).symm
      · cases j <;> rfl
    rw [eq] at seq
    refine BitOracleReplace.Segment.extend seq ?_
    change _ + _ * Loop.passTime P.machine f.length (R.width w) src.length _ +
      (src.length + 1 + (2 * c.length + f.length + 4)) ≤ _
    rw [len, tape]; exact le_rfl
  let A_g := timedGenerator g
  let c_end := haltList (Loop.machine P.machine).base
    ((Loop.output P R w t).map (Loop.machine P.machine).outputAlphabet.symm)
  obtain ⟨log, tr⟩ := TraceWithin.of_run (Loop.machine P.machine).queryAt hloop
  have hfront : TM2OutputsInTime A_g.tm ((Loop.original P R a).map A_g.inputAlphabet.symm)
      (some ((Loop.formatted P R a).map A_g.outputAlphabet.symm)) (g.clock.eval (Loop.original P R a).length) := by
    rw [← hg a]; exact A_g.outputsFun _
  have hpre := BitOraclePrecompose.precompose_trace (A := A_g.tm) (B := Loop.machine P.machine)
    (oracle := O) (input := A_g.inputAlphabet) (output := A_g.outputAlphabet)
    _ (Loop.formatted P R a) c_end rfl _ _ log hfront tr
  have hfin : BitOraclePrecompose.finished A_g.tm (Loop.machine P.machine) c_end =
      haltList M.base ((Loop.output P R w t).map M.outputAlphabet.symm) := by
    let := (Loop.machine P.machine).base.kDecidableEq
    refine congrArg (Turing.TM2.Cfg.mk _ _) ?_
    apply StackPhaseLink.place_agrees _ (fun _ _ e => Option.some.inj (Sum.inr.inj e))
    · intro k; by_cases e : k = (Loop.machine P.machine).base.k₁
      · subst e; exact (BitMachineCompose.halt_at M.base _).trans (BitMachineCompose.halt_at (Loop.machine P.machine).base _).symm
      · exact (BitMachineCompose.halt_else M.base _ (fun h => e (Option.some.inj (Sum.inr.inj h)))).trans
          (BitMachineCompose.halt_else (Loop.machine P.machine).base _ e).symm
    · intro k hk; refine (BitMachineCompose.halt_else M.base _ (fun h => hk ⟨_, h.symm⟩)).trans ?_
      rcases k with k | (_ | k)
      · rfl
      · rfl
      · exact (hk ⟨k, rfl⟩).elim
  rw [hfin] at hpre
  have first : BitOracleSequence.Clean M O (Loop.original P R a) (Loop.output P R w t) ((Loop.combined P R g).eval w.length) := by
    rw [Loop.combined_eq P R g a]; exact hpre.to_run
  have joined := BitOracleSequence.run M (AdaptiveBit.ordinary H) O ⟨(fun h => by cases h), (fun h => by cases h)⟩ first
    (AdaptiveBit.ordinary_run H O (Loop.output P R w t))
  have hsz : (Loop.output P R w t).length = outSz.eval w.length := by
    have len : (Loop.candidate P R w t).length = R.width w := (R.tree_size w _).1
    have eq : (frame w (Loop.candidate P R w t)).length = R.size w := by
      simp only [frame, List.length_append, unary_length, len, PrefixSearch.Task.size]
    rw [Loop.output_eq, frame, List.append_nil, List.length_append, unary_length, eq]
    simp only [outSz, eval_add, eval_one, Loop.req_eval]
  rw [hsz] at joined
  change Returns (BitOracleSequence.sequence M (AdaptiveBit.ordinary H)) O (beforeInput w t) _ _
  have hT_eq : T.eval w.length = (Loop.combined P R g).eval w.length + H.clock.eval (outSz.eval w.length) +
      2 * outSz.eval w.length + 4 := by simp only [T, eval_add, eval_comp, eval_mul, eval_ofNat]
  rw [hT_eq]; exact joined

set_option maxHeartbeats 800000 in
/-- Relativized Sipser–Gács–Lautemann theorem: `BPP^O ⊆ Σ₂^{p, O}` for every oracle `O`. -/
theorem randomized_with_in_sigma_two_oracle {O K : List Bool → Prop}
    (h : RandomizedWith O K) : InSigmaTwoOracle O K := by
  obtain ⟨M, p, t, hM⟩ := h
  choose out0 run0 err0 using hM
  let kP : Polynomial Nat := p + C 100
  let repsP : Polynomial Nat := C 2 * kP
  let c1P : Polynomial Nat := repsP * p
  let t1P : Polynomial Nat := BitOracleRepeat.clock M p repsP t
  let M1 := BitOracleRepeat.machine M p repsP
  let shP : Polynomial Nat := repsP * p + 1
  let pQ : Polynomial Nat := shP * c1P
  let qQ : Polynomial Nat := c1P
  -- Wrapper runs `M1` on `(w, v ⊕ s_j)` given a framed `PrefixSearch` request `frame (beforeInput (beforeInput w u) v) (unary idx ++ prev)`.
  have hpQ_eq (n : Nat) : pQ.eval n = shP.eval n * c1P.eval n := by simp only [pQ, eval_mul]
  have hc1_eq (n : Nat) : c1P.eval n = repsP.eval n * p.eval n := by simp only [c1P, eval_mul]
  let parseW (q : List Bool) : List Bool :=
    let base := UniformTwo.word q
    UniformTwo.word (UniformTwo.word base)
  let xorTape (w : List Bool) (u : Transcript (pQ.eval w.length)) (v : Transcript (qQ.eval w.length))
      (idx : Nat) : Transcript (c1P.eval w.length) :=
    let j : Fin (shP.eval w.length) :=
      if hj : idx < shP.eval w.length then ⟨idx, hj⟩ else ⟨0, by simp [shP]⟩
    let sj := AdaptiveSATBlocks.readTable (m := shP.eval w.length) (n := c1P.eval w.length)
      (trCast (hpQ_eq w.length) u) j
    fun i => v i ^^ sj i
  let R : PrefixSearch.Task := ⟨shP, fun _ _ => false⟩
  let buildArg (q : List Bool) : List Bool :=
    let base := UniformTwo.word q
    let tail := (CountAccess.argument q).drop (CountAccess.index q)
    let idx := CountAccess.index tail
    let wu := UniformTwo.word base
    let vBits := (CountAccess.argument base).drop (CountAccess.index base)
    let w := UniformTwo.word wu
    let uBits := (CountAccess.argument wu).drop (CountAccess.index wu)
    let n := w.length
    let c1 := c1P.eval n
    let sh := shP.eval n
    let j := if idx < sh then idx else 0
    if uBits.length = sh * c1 ∧ vBits.length = c1 then
      beforeInput w (fun i : Fin c1 => vBits[i.val]?.getD false ^^ uBits[j * c1 + i.val]?.getD false)
    else beforeInput w (fun _ : Fin c1 => false)
  have hbuild_len (q : List Bool) : ∃ (w : List Bool) (tp : Transcript (c1P.eval w.length)),
      buildArg q = beforeInput w tp ∧ w.length ≤ q.length := by
    let w0 := UniformTwo.word (UniformTwo.word (UniformTwo.word q))
    have hwl : ∀ s : List Bool, (UniformTwo.word s).length ≤ s.length := fun s => by
      simp only [UniformTwo.word, CountAccess.argument, List.length_take, List.length_drop]; omega
    have hle : w0.length ≤ q.length := (hwl _).trans ((hwl _).trans (hwl _))
    dsimp only [buildArg]
    split
    · exact ⟨w0, _, rfl, hle⟩
    · exact ⟨w0, _, rfl, hle⟩
  have hbuild_w : Writes (id : List Bool → List Bool) buildArg := by
    have hin := Writes.input (id : List Bool → List Bool)
    have unfr : ∀ {A : Type} {s f : A → List Bool}, Writes s f →
        Writes s (fun a => UniformTwo.word (f a)) ∧ Writes s (fun a => (CountAccess.argument (f a)).drop (CountAccess.index (f a))) := by
      intro A s f hf
      have hidx := (CountAccess.read hf).1
      have harg := (CountAccess.read hf).2
      exact ⟨harg.take hidx, harg.drop hidx⟩
    obtain ⟨hbase, htail⟩ := unfr hin
    obtain ⟨hwu, hv⟩ := unfr hbase
    obtain ⟨hw, hu⟩ := unfr hwu
    have hidx := (CountAccess.read htail).1
    have hn := hw.length
    have hc1 := Counts.eval hn c1P
    have hsh := Counts.eval hn shP
    let jFn (q : List Bool) :=
      if CountAccess.index ((CountAccess.argument q).drop (CountAccess.index q)) < shP.eval (parseW q).length
      then CountAccess.index ((CountAccess.argument q).drop (CountAccess.index q)) else 0
    have hj : Counts (id : List Bool → List Bool) jFn :=
      (Writes.branch (Counts.lt hidx hsh) hidx (Counts.constant _ 0)).eq fun q => by
        dsimp only [jFn, parseW, id_eq]
        by_cases hlt : CountAccess.index ((CountAccess.argument q).drop (CountAccess.index q)) <
            shP.eval (UniformTwo.word (UniformTwo.word (UniformTwo.word q))).length
        · change (if decide _ = true then List.replicate _ true else List.replicate 0 true) = List.replicate _ true
          simp only [hlt, decide_true, ↓reduceIte]
        · change (if decide _ = true then List.replicate _ true else List.replicate 0 true) = List.replicate _ true
          simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hcond := Tests.and (Counts.equal hu.length (Counts.mul hsh hc1)) (Counts.equal hv.length hc1)
    have hxor : Writes (id : List Bool → List Bool) (fun q => List.ofFn fun i : Fin (c1P.eval (parseW q).length) =>
        ((CountAccess.argument (UniformTwo.word q)).drop (CountAccess.index (UniformTwo.word q)))[i.val]?.getD false ^^
        ((CountAccess.argument (UniformTwo.word (UniformTwo.word q))).drop (CountAccess.index (UniformTwo.word (UniformTwo.word q))))[(if CountAccess.index ((CountAccess.argument q).drop (CountAccess.index q)) < shP.eval (parseW q).length then CountAccess.index ((CountAccess.argument q).drop (CountAccess.index q)) else 0) * c1P.eval (parseW q).length + i.val]?.getD false) := by
      refine Writes.digits hc1 _ ?_
      let rc1 (q : List Bool) := c1P.eval (parseW q).length
      have b1 := (hv.row rc1).bit (Counts.column _ rc1)
      have b2 := (hu.row rc1).bit (Counts.add (Counts.mul (Counts.row hj rc1) (Counts.row hc1 rc1)) (Counts.column _ rc1))
      exact ((b1.and b2.not).or (b1.not.and b2)).same fun _ => by
        have hb : ∀ x y : Bool, ((x && !y) || (!x && y)) = (x ^^ y) := by decide
        exact hb _ _
    have hzeros : Writes (id : List Bool → List Bool) (fun q => List.ofFn fun _ : Fin (c1P.eval (parseW q).length) => false) :=
      (Writes.zeros hc1).eq fun _ => (List.ofFn_const _ _).symm
    exact (Writes.branch hcond (hw.pair hxor) (hw.pair hzeros)).eq fun q => by
      dsimp only [buildArg, parseW, beforeInput, id_eq]
      by_cases h1 : ((CountAccess.argument (UniformTwo.word (UniformTwo.word q))).drop (CountAccess.index (UniformTwo.word (UniformTwo.word q)))).length =
          shP.eval (UniformTwo.word (UniformTwo.word (UniformTwo.word q))).length * c1P.eval (UniformTwo.word (UniformTwo.word (UniformTwo.word q))).length
      · by_cases h2 : ((CountAccess.argument (UniformTwo.word q)).drop (CountAccess.index (UniformTwo.word q))).length =
            c1P.eval (UniformTwo.word (UniformTwo.word (UniformTwo.word q))).length
        · change (if (decide _ && decide _) = true then _ else _) = _; simp only [h1, h2, decide_true, Bool.true_and, and_self, ↓reduceIte]
        · change (if (decide _ && decide _) = true then _ else _) = _; simp only [h1, h2, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, and_false, ↓reduceIte]
      · change (if (decide _ && decide _) = true then _ else _) = _; simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte]
  choose argW argT harg_eq harg_le using hbuild_len
  let out1 (q : List Bool) : Bool :=
    BitOracleRepeat.majorityVote (out0 (argW q)) (splitTapes (trCast (hc1_eq (argW q).length) (argT q)))
  have ret_mono : ∀ {A : Machine} {O : List Bool → Bool} {raw out : List Bool} {t1 t2 : Nat},
      Returns A O raw out t1 → t1 ≤ t2 → Returns A O raw out t2 := by
    rintro A O raw out t1 t2 ⟨c, ⟨ev⟩, hl, ho⟩ hle
    exact ⟨c, ⟨⟨ev.1, ev.2.trans hle⟩⟩, hl, ho⟩
  have hcast_bi : ∀ {m n : Nat} (he : m = n) (w0 : List Bool) (tp : Transcript m),
      beforeInput w0 (trCast he tp) = beforeInput w0 tp := by
    rintro m _ rfl _ _; rfl
  have hrun1 (q : List Bool) : Returns M1 (characteristic O) (buildArg q) [out1 q] (t1P.eval q.length) := by
    rw [harg_eq q]
    have hr : Returns M1 (characteristic O)
        (beforeInput (argW q) (trCast (hc1_eq (argW q).length) (argT q)))
        [out1 q] (t1P.eval (argW q).length) :=
      BitOracleRepeat.run_tape M p repsP (characteristic O) t (argW q) (out0 (argW q)) (run0 (argW q))
        (trCast (hc1_eq (argW q).length) (argT q))
    rw [hcast_bi (hc1_eq (argW q).length)] at hr
    exact ret_mono hr (nat_polynomial_eval_monotone t1P (harg_le q))
  have hprep : Writes (fun q : List Bool => beforeInput q (fun _ : Fin (Polynomial.eval q.length 0) => false)) buildArg := by
    have hin : Writes (fun q : List Bool => beforeInput q (fun _ : Fin (Polynomial.eval q.length 0) => false))
        (fun q => frame q []) :=
      (Writes.input _).eq fun q => by simp [beforeInput]
    exact hbuild_w.pull id (read_frame (w := id) (r := fun _ => []) hin).1
  obtain ⟨MW, tW, hMW⟩ := hprep.thenOracle (n := List.length) (z := fun q => [out1 q]) (M := M1)
    (C 2 * X + 1) t1P
    (fun q => by simp [beforeInput, frame, unary_length]; omega) hrun1
  let PT : Tester := ⟨MW, 0, tW, fun q _ => out1 q⟩
  have hPT : ∀ (q : List Bool) (tp : Transcript (PT.coins.eval q.length)),
      BitOracleRepeat.DecidesOn PT.machine (characteristic O) (beforeInput q tp) (PT.time.eval q.length) (PT.out q tp) := by
    intro q tp
    have htp : tp = fun _ => false := funext fun i => False.elim (by simpa [PT] using i.isLt)
    rw [htp]; exact hMW q
  -- Post-processor checks whether `candidate` contains at least one `false` (i.e. some shift accepted).
  obtain ⟨Hpost, hHpost⟩ : Writes (fun z : List Bool × List Bool => frame (frame z.1 z.2) [])
      (fun z => [z.2.any (!·)]) := by
    obtain ⟨hp, _⟩ := read_frame (s := fun z : List Bool × List Bool => frame (frame z.1 z.2) [])
      (w := fun z => frame z.1 z.2) (r := fun _ => []) (Writes.input _)
    obtain ⟨_, hs⟩ := read_frame (w := Prod.fst) (r := Prod.snd) hp
    have hbits : Writes _ (fun z : List Bool × List Bool => List.ofFn z.2.get) := hs.eq fun _ => by simp
    have hcnt := Counts.bits hs.length (fun z i => !z.2.get i)
      (Tests.digit (f := fun u : Rows (fun z : List Bool × List Bool => z.2.length) => u.1.2.get)
        (hbits.row _) (fun u => u.2) (Counts.column _ _)).not
    exact (Counts.lt (Counts.constant _ 0) hcnt).same fun z => Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true', countBits, List.sum_ofFn]
      constructor
      · intro hpos
        by_contra hall
        have hz : (∑ i : Fin z.2.length, if z.2.get i = false then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            cases hbi : z.2.get i
            · exact (hall ⟨false, hbi ▸ List.getElem_mem i.isLt, rfl⟩).elim
            · rfl
        rw [hz] at hpos; exact Nat.lt_irrefl 0 hpos
      · rintro ⟨b, hb, hbf⟩
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
        have hi0 : 0 < (if z.2.get ⟨i, hi⟩ = false then 1 else 0) := by simp [List.get_eq_getElem, hget, hbf]
        have hsum_ge := Finset.single_le_sum (f := fun j : Fin z.2.length => if z.2.get j = false then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i, hi⟩)
        exact lt_of_lt_of_le hi0 hsum_ge)
  obtain ⟨BL, tBL, hBL⟩ := loop_timed_rel PT R Hpost (characteristic O) hPT
  let Dom := Σ w : List Bool, Transcript (pQ.eval w.length) × Transcript (qQ.eval w.length)
  let src (a : Dom) := beforeInput (beforeInput a.1 a.2.1) a.2.2
  have hinLen (a : Dom) : (src a).length = (C 2 * (C 2 * X + 1 + pQ) + 1 + qQ).eval a.1.length := by
    simp [src, beforeInput, frame, unary_length]; omega
  have hwrap : Writes src (fun a => beforeInput (src a) (fun _ : Fin (PT.coins.eval (R.size (src a))) => false)) :=
    ((Writes.input src).pair (Writes.fixed src [])).eq fun a => by
      simp [beforeInput, PT]
  obtain ⟨Bfin, tFin, hBfin⟩ := hwrap.thenOracle (n := fun a => a.1.length)
    (z := fun a => Hpost.generate (Loop.output PT R (src a) (fun _ => false))) (M := BL)
    (C 2 * (C 2 * X + 1 + pQ) + 1 + qQ) (tBL.comp (C 2 * (C 2 * X + 1 + pQ) + 1 + qQ))
    hinLen
    (fun a => by rw [eval_comp, ← hinLen a]; exact hBL (src a) (fun _ => false))
  refine ⟨Bfin, pQ, qQ, tFin, fun w => ?_⟩
  let evalShift (u : Transcript (pQ.eval w.length)) (v : Transcript (qQ.eval w.length)) (idx : Nat) : Bool :=
    BitOracleRepeat.majorityVote (out0 w) (splitTapes (trCast (hc1_eq w.length) (xorTape w u v idx)))
  have hout_eq (u : Transcript (pQ.eval w.length)) (v : Transcript (qQ.eval w.length)) :
      Hpost.generate (Loop.output PT R (src ⟨w, u, v⟩) (fun _ => false)) =
        [decide (∃ j : Fin (shP.eval w.length), evalShift u v j.val = true)] := by
    rw [Loop.output_eq, hHpost (src ⟨w, u, v⟩, Loop.candidate PT R (src ⟨w, u, v⟩) (fun _ => false))]
    have hgrow_eq : ∀ (k : Nat) (s : List Bool), k + s.length = R.width (src ⟨w, u, v⟩) →
        (PrefixSearch.Task.grow (src ⟨w, u, v⟩) k s).eval (PT.oracle (n := R.size (src ⟨w, u, v⟩)) (fun _ => false)) =
          (List.ofFn fun i : Fin k => !evalShift u v i.val) ++ s := by
      intro k; induction k with
      | zero => intro s _; rfl
      | succ k ih =>
        intro s he
        simp only [PrefixSearch.Task.grow, OracleDecision.eval]
        have hlen : (PrefixSearch.Task.request (src ⟨w, u, v⟩) k s).length = R.size (src ⟨w, u, v⟩) := by
          simp only [PrefixSearch.Task.request, frame, List.length_append, unary_length, PrefixSearch.Task.size, he]
        have hba : buildArg (PrefixSearch.Task.request (src ⟨w, u, v⟩) k s) =
            beforeInput w (xorTape w u v k) := by
          dsimp only [buildArg, PrefixSearch.Task.request, src, beforeInput]
          rw [UniformTwo.unframe, UniformTwo.unframe, UniformTwo.unframe]
          have hdrop : ∀ a b : List Bool, (CountAccess.argument (frame a b)).drop (CountAccess.index (frame a b)) = b :=
            fun a b => by rw [frame, List.append_assoc, CountAccess.argument_eq, CountAccess.index_eq, List.drop_left]
          rw [hdrop, hdrop, hdrop, CountAccess.index_eq]
          simp only [List.length_ofFn, pQ, qQ, eval_mul, and_self, ↓reduceIte]
          congr 1; refine List.ext_getElem (by simp only [List.length_ofFn]) fun i hi _ => ?_
          simp only [List.length_ofFn] at hi
          have hsh_pos : 0 < shP.eval w.length := by simp only [shP, eval_add, eval_one]; omega
          have hv_eq : (List.ofFn v)[i]?.getD false = v ⟨i, hi⟩ := by
            rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi), Option.getD_some, List.getElem_ofFn]
          rw [List.getElem_ofFn, List.getElem_ofFn]
          dsimp only [xorTape, AdaptiveSATBlocks.readTable, trCast]
          by_cases hk : k < shP.eval w.length
          · have hlt : k * c1P.eval w.length + i < shP.eval w.length * c1P.eval w.length := by
              calc k * c1P.eval w.length + i < k * c1P.eval w.length + c1P.eval w.length := Nat.add_lt_add_left hi _
                _ = (k + 1) * c1P.eval w.length := (Nat.succ_mul k _).symm
                _ ≤ shP.eval w.length * c1P.eval w.length := Nat.mul_le_mul_right _ hk
            rw [ite_eq_left hk, dite_eq_left hk, hv_eq,
              List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt), Option.getD_some, List.getElem_ofFn]
            exact congrArg (fun idx => v ⟨i, hi⟩ ^^ u idx) (Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]))
          · have hlt : 0 * c1P.eval w.length + i < shP.eval w.length * c1P.eval w.length := by
              rw [Nat.zero_mul, Nat.zero_add]; exact hi.trans_le (Nat.le_mul_of_pos_left _ hsh_pos)
            rw [ite_eq_right hk, dite_eq_right hk, hv_eq,
              List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt), Option.getD_some, List.getElem_ofFn]
            exact congrArg (fun idx => v ⟨i, hi⟩ ^^ u idx) (Fin.ext (by simp [finProdFinEquiv]))
        have hrun_eq : out1 (PrefixSearch.Task.request (src ⟨w, u, v⟩) k s) = evalShift u v k := by
          have hr1 := hrun1 (PrefixSearch.Task.request (src ⟨w, u, v⟩) k s)
          rw [hba] at hr1
          have hr2 : Returns M1 (characteristic O)
              (beforeInput w (trCast (hc1_eq w.length) (xorTape w u v k)))
              [evalShift u v k] (t1P.eval w.length) :=
            BitOracleRepeat.run_tape M p repsP (characteristic O) t w (out0 w) (run0 w)
              (trCast (hc1_eq w.length) (xorTape w u v k))
          rw [hcast_bi (hc1_eq w.length)] at hr2
          have hwl : w.length ≤ (PrefixSearch.Task.request (src ⟨w, u, v⟩) k s).length := by
            simp only [PrefixSearch.Task.request, src, beforeInput, frame, List.length_append, unary_length, List.length_ofFn]; omega
          have hr2' := ret_mono hr2 (nat_polynomial_eval_monotone t1P hwl)
          exact (List.cons.inj (returns_unique hr1 hr2')).1
        have hor : PT.oracle (n := R.size (src ⟨w, u, v⟩)) (fun _ => false) (PrefixSearch.Task.request (src ⟨w, u, v⟩) k s) = evalShift u v k := by
          unfold Tester.oracle; rw [dite_eq_left hlen]; exact hrun_eq
        rw [hor, ih _ (by simp only [List.length_cons]; omega), List.ofFn_succ_last, List.append_assoc,
          List.singleton_append]
        rfl
    have hcand : Loop.candidate PT R (src ⟨w, u, v⟩) (fun _ => false) =
        List.ofFn fun i : Fin (R.width (src ⟨w, u, v⟩)) => !evalShift u v i.val := by
      simpa [Loop.candidate, PrefixSearch.Task.tree] using hgrow_eq (R.width (src ⟨w, u, v⟩)) [] (by simp)
    rw [hcand]
    dsimp only; congr 1; apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_ofFn, Bool.not_eq_true', Bool.not_eq_false',
      exists_exists_eq_and, decide_eq_true_eq]
    have hsh_le : shP.eval w.length ≤ R.width (src ⟨w, u, v⟩) := by
      have hlen_w : w.length ≤ (src ⟨w, u, v⟩).length := by
        simp only [src, beforeInput, frame, List.length_append, unary_length, List.length_ofFn]; omega
      dsimp only [R, PrefixSearch.Task.width]
      exact (nat_polynomial_eval_monotone shP hlen_w).trans (Nat.le_succ _)
    constructor
    · rintro ⟨i, hi⟩
      by_cases hj : i.val < shP.eval w.length
      · exact ⟨⟨i.val, hj⟩, hi⟩
      · refine ⟨⟨0, by simp [shP]⟩, ?_⟩
        have hxt0 : xorTape w u v i.val = xorTape w u v 0 := by
          funext t; dsimp only [xorTape]; rw [dite_eq_right hj, dite_eq_left (by simp [shP])]
        dsimp only [evalShift] at hi ⊢; rwa [← hxt0]
    · rintro ⟨j, hj⟩
      exact ⟨⟨j.val, j.isLt.trans_le hsh_le⟩, hj⟩
  refine ⟨fun u v => ⟨_, by rw [← hout_eq u v]; exact hBfin ⟨w, u, v⟩⟩, ?_⟩
  have hcov_iff : (∃ u : Transcript (pQ.eval w.length), ∀ v : Transcript (qQ.eval w.length),
      Returns Bfin (characteristic O) (beforeInput (beforeInput w u) v) [true] (tFin.eval w.length)) ↔
      (∃ u : Transcript (pQ.eval w.length), ∀ v : Transcript (qQ.eval w.length),
        ∃ j : Fin (shP.eval w.length), evalShift u v j.val = true) := by
    constructor
    · rintro ⟨u, hu⟩; refine ⟨u, fun v => ?_⟩
      have h1 := hBfin ⟨w, u, v⟩; rw [hout_eq] at h1
      have h2 := returns_unique h1 (hu v)
      simpa using h2
    · rintro ⟨u, hu⟩; refine ⟨u, fun v => ?_⟩
      have h1 := hBfin ⟨w, u, v⟩; rw [hout_eq, decide_eq_true (hu v)] at h1; exact h1
  rw [hcov_iff]
  -- Apply `majority_shift_cover_at` on the XOR group `Transcript d = Fin d → Bool`.
  let d := p.eval w.length
  let k := kP.eval w.length
  let _instBoolGrp : Group Bool :=
    { mul := xor
      one := false
      inv := id
      mul_assoc := Bool.xor_assoc
      one_mul := Bool.false_xor
      mul_one := Bool.xor_false
      inv_mul_cancel := fun a => by cases a <;> rfl }
  have hc1_2k : c1P.eval w.length = 2 * k * d := by simp only [c1P, repsP, d, k, eval_mul, eval_C]
  let eBlock : Transcript (c1P.eval w.length) ≃ (Fin (2 * k) → Transcript d) :=
    (trCastEquiv hc1_2k).trans (splitTapes (copies := 2 * k) (coins := d))
  have hlaut := majority_shift_cover_at (G := Transcript d) d k (by simp [d])
    (by simp [k, kP]) (by simp [d, k, kP]) (out0 w) (characteristic K w) (err0 w)
  have hsh_eq : shP.eval w.length = 2 * k * d + 1 := by simp [shP, repsP, k, d]
  have hmaj_iff (tp : Transcript (c1P.eval w.length)) :
      BitOracleRepeat.majorityVote (out0 w) (splitTapes (trCast (hc1_eq w.length) tp)) = true ↔
        eBlock tp ∈ majorityAccept (out0 w) k := by
    classical
    unfold BitOracleRepeat.majorityVote majorityAccept
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    let vs := List.ofFn fun i : Fin (2 * k) => out0 w (eBlock tp i)
    have hlen : vs.length = 2 * k := List.length_ofFn
    have hsum : vs.count true + vs.count false = 2 * k := by
      have : ∀ l : List Bool, l.count true + l.count false = l.length := by
        intro l; induction l with | nil => rfl | cons b bs ih => cases b <;> simp <;> omega
      rw [this, hlen]
    have hrep : repetitionErrors (fun g => out0 w g = true) (eBlock tp) = vs.count true := by
      unfold repetitionErrors vs
      rw [List.count_eq_countP, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter,
        List.toFinset_finRange, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hb : out0 w (eBlock tp i) <;> simp [hb, indicator, Function.comp]
    have hvs_eq : (List.ofFn fun i : Fin (repsP.eval w.length) => out0 w (splitTapes (trCast (hc1_eq w.length) tp) i)) = vs := by
      have hre : repsP.eval w.length = 2 * k := by simp only [repsP, k, eval_mul, eval_C]
      refine List.ext_getElem (by simp only [vs, List.length_ofFn, hre]) fun i hi1 hi2 => ?_
      simp only [List.length_ofFn] at hi1 hi2
      simp only [vs, List.getElem_ofFn, eBlock, Equiv.trans_apply, trCastEquiv_apply, splitTapes]
      exact congrArg (out0 w) (funext fun j => congrArg tp (Fin.ext (by simp [finProdFinEquiv, d])))
    rw [hvs_eq, hrep]; omega
  have hxor_mul (a b : Transcript (c1P.eval w.length)) :
      eBlock (fun i => a i ^^ b i) = eBlock a * eBlock b := rfl
  have hKw : K w ↔ characteristic K w = true := by
    change K w ↔ @decide (K w) (Classical.propDecidable _) = true
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm
  rw [hKw, ← hlaut]
  constructor
  · rintro ⟨shifts, hsh⟩
    let eSh : Fin (shP.eval w.length) ≃ Fin (2 * k * d + 1) := Equiv.cast (congrArg Fin hsh_eq)
    let uRaw := (readTableEquiv (shP.eval w.length) (c1P.eval w.length)).symm
      (fun j => eBlock.symm (shifts (eSh j)))
    refine ⟨trCast (hpQ_eq w.length).symm uRaw, fun v => ?_⟩
    obtain ⟨j, hj⟩ := hsh (eBlock v)
    refine ⟨eSh.symm j, (hmaj_iff _).mpr ?_⟩
    have hxt : xorTape w (trCast (hpQ_eq w.length).symm uRaw) v (eSh.symm j).val =
        fun i => v i ^^ eBlock.symm (shifts j) i := by
      funext i; dsimp only [xorTape]; rw [dite_eq_left (eSh.symm j).isLt]
      have hur := congrFun ((readTableEquiv (shP.eval w.length) (c1P.eval w.length)).apply_symm_apply
        (fun r => eBlock.symm (shifts (eSh r)))) (eSh.symm j)
      change (v i ^^ AdaptiveSATBlocks.readTable uRaw (eSh.symm j) i) = _
      change AdaptiveSATBlocks.readTable uRaw (eSh.symm j) = eBlock.symm (shifts (eSh (eSh.symm j))) at hur
      rw [hur, eSh.apply_symm_apply]
    rw [hxt, hxor_mul, eBlock.apply_symm_apply]; exact hj
  · rintro ⟨u, hu⟩
    let eSh : Fin (2 * k * d + 1) ≃ Fin (shP.eval w.length) := Equiv.cast (congrArg Fin hsh_eq.symm)
    refine ⟨fun j => eBlock (AdaptiveSATBlocks.readTable (m := shP.eval w.length) (n := c1P.eval w.length)
      (trCast (hpQ_eq w.length) u) (eSh j)), fun g => ?_⟩
    obtain ⟨j, hj⟩ := hu (eBlock.symm g)
    refine ⟨eSh.symm j, ?_⟩
    have hj' := (hmaj_iff (xorTape w u (eBlock.symm g) j.val)).mp hj
    have hxt : xorTape w u (eBlock.symm g) j.val =
        fun i => eBlock.symm g i ^^ AdaptiveSATBlocks.readTable (m := shP.eval w.length)
          (n := c1P.eval w.length) (trCast (hpQ_eq w.length) u) j i := by
      funext i; dsimp only [xorTape]; rw [dite_eq_left j.isLt]
    rw [hxt, hxor_mul, eBlock.apply_symm_apply] at hj'
    simpa only [eSh, Equiv.apply_symm_apply] using hj'

private theorem in_pi_two_iff_not {K : List Bool → Prop} :
    InPiTwo K ↔ InSigmaTwo (fun w => ¬ K w) := Iff.rfl

/-- **L1 collapse of `PH` to `Σ₂^p = Π₂^p`** (using `H2Lowness.ArvindKoblerNPMVLowness`
as an explicit hypothesis). -/
theorem l1_collapse_ph {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (I : WeakListInterface L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := by
  have hlow : LowForSigmaTwo L := hak L hchk (l1_two_sided_advice I)
  have hph_s2 : InPH = InSigmaTwo := funext fun K => propext ⟨fun hK => hlow K (hcov K hK), sigma_two_ph⟩
  have hs2_p2 : InSigmaTwo = InPiTwo := by
    funext K; apply propext; constructor
    · intro hK
      have hnot_ph : InPH (fun w => ¬ K w) := pi_two_ph (by
        change InSigmaTwo (fun w => ¬ ¬ K w)
        simpa [not_not] using hK)
      exact hlow _ (hcov _ hnot_ph)
    · intro hK; exact hlow K (hcov K (pi_two_ph hK))
  exact ⟨hph_s2, hs2_p2⟩

/-- **L1 collapse of `PH`** when `PH ⊆ BPP^L` (discharged via relativized Lautemann). -/
theorem l1_collapse_ph_bpp {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (I : WeakListInterface L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → RandomizedWith L K) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo :=
  l1_collapse_ph hak I hchk fun K hK => randomized_with_in_sigma_two_oracle (hcov K hK)

/-- **L1 collapse specialized to `parityLanguage`** (using `parity_uniform_checkable`
and `ph_in_sigma_two_oracle_parity`). -/
theorem l1_collapse_ph_parity (hak : ArvindKoblerNPMVLowness)
    (I : WeakListInterface BitOracleCount.parityLanguage) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo :=
  l1_collapse_ph hak I parity_uniform_checkable fun _ => ph_in_sigma_two_oracle_parity

/-- **L1 collapse including `ZPP^NP = BPP^NP`** when `PH ⊆ BPP^NP`. -/
theorem l1_collapse_zpp {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (I : WeakListInterface L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (hbpp : ∀ K, InPH K → InBPPNP K) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = InZPPNP ∧ InZPPNP = InBPPNP := by
  obtain ⟨e1, e2⟩ := l1_collapse_ph hak I hchk hcov
  have hph_zpp : ∀ K, InPH K → InZPPNP K := by
    intro K hK
    have hsat := bpp_np_iff_sat.mp (hbpp K hK)
    have hans_s2 : InSigmaTwo (answerLanguage K) := e1 ▸ sat_bpp_in_ph (answer_bpp hsat)
    obtain ⟨R, defn, ver, rph⟩ := SecondLevel.certificates hans_s2
    obtain ⟨A, runs, acc⟩ := Tester.amplified R (bpp_np_iff_sat.mp (hbpp _ rph))
    obtain ⟨M, q, finder⟩ := Loop.finds A R runs (A.reliable R acc defn)
    exact zpp_np_iff_restart_sat.mpr (verify_candidate defn ver finder)
  have ep2_z : InPiTwo = InZPPNP :=
    funext fun K => propext ⟨fun hK => hph_zpp K (pi_two_ph hK), fun hK => e2 ▸ e1 ▸ zpp_np_ph hK⟩
  have ez_b : InZPPNP = InBPPNP :=
    funext fun K => propext ⟨zpp_np_subset_bpp_np, fun hK => hph_zpp K (sat_bpp_in_ph (bpp_np_iff_sat.mp hK))⟩
  exact ⟨e1, e2, ep2_z, ez_b⟩

/-- **L1 collapse including `P^#P = PH`** when `P^#P ⊆ Σ₂^{p, L}`. -/
theorem l1_collapse_pp {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (I : WeakListInterface L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (hsharp : ∀ K, InPSharpP K → InSigmaTwoOracle L K) :
    InPSharpP = InPH ∧ InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := by
  obtain ⟨e1, e2⟩ := l1_collapse_ph hak I hchk hcov
  have hlow : LowForSigmaTwo L := hak L hchk (l1_two_sided_advice I)
  have e0 : InPSharpP = InPH :=
    funext fun K => propext ⟨fun hK => sigma_two_ph (hlow K (hsharp K hK)), ph_sharp⟩
  exact ⟨e0, e1, e2⟩

end NPOracle.WeakList
