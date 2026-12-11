import Theoretical.LocalCert.LocalCertAMAMModel
import Theoretical.Hierarchy.H2.H2LownessReplay
import Theoretical.Hierarchy.Advice.FiniteConcentration
import Mathlib.Data.Nat.Log

open scoped BigOperators

namespace NPOracle.LocalCert

open Polynomial BitEmit SATQueryCertificate RawSATBatch ThresholdEncoding
  AdaptiveSATBlocks BinaryResidue H2Lowness FiniteConcentration
  TodaExistential.Timed

section CountHelpers

theorem eventCount_equiv {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) :
    eventCount X (fun x => P (e x)) = eventCount Y P := by
  rw [eventCount_card, eventCount_card]
  exact Nat.card_congr (e.subtypeEquiv (p := fun x => P (e x)) (q := P) (fun _ => Iff.rfl))

theorem eventCount_union_fin {Ω I : Type} [Fintype Ω] [Fintype I] (P : I → Ω → Prop) :
    eventCount Ω (fun x => ∃ i, P i x) ≤ ∑ i, eventCount Ω (P i) := by
  classical
  let part (i : I) := @Finset.filter Ω (P i) (fun _ => Classical.propDecidable _) Finset.univ
  have h : @Finset.filter Ω (fun x => ∃ i, P i x) (fun _ => Classical.propDecidable _) Finset.univ =
      Finset.univ.biUnion part := by ext x; simp [part]
  unfold eventCount; rw [h]; exact Finset.card_biUnion_le

theorem eventCount_compl {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    eventCount Ω (fun x => ¬ P x) + eventCount Ω P = Fintype.card Ω := by
  classical
  simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
  calc _ = ∑ _x : Ω, (1 : Nat) := Finset.sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]
    _ = _ := by simp

theorem eventCount_le_card {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    eventCount Ω P ≤ Fintype.card Ω := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem eventCount_pair {A B : Type} [Fintype A] [Fintype B] (P : A × B → Prop) :
    eventCount (A × B) P = ∑ a : A, eventCount B (fun b => P (a, b)) := by
  classical
  simp only [eventCount, Finset.card_filter, Fintype.sum_prod_type]

def tableEquiv (m n : Nat) : (Fin m → Transcript n) ≃ Transcript (m * n) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

theorem readTable_tableEquiv {m n : Nat} (f : Fin m → Transcript n) (i : Fin m) :
    AdaptiveSATBlocks.readTable (tableEquiv m n f) i = f i := by
  funext j; simp [tableEquiv, AdaptiveSATBlocks.readTable]

def pairEquiv (m n : Nat) : (Transcript m × Transcript n) ≃ Transcript (m + n) :=
  { toFun := fun ab i => if h : i.val < m then ab.1 ⟨i.val, h⟩ else ab.2 ⟨i.val - m, by omega⟩
    invFun := readPair
    left_inv := fun ab => by
      apply Prod.ext <;> funext i
      · simp [readPair]
      · simp [readPair]
    right_inv := fun t => by
      funext i
      by_cases h : i.val < m
      · simp [readPair, h]
      · simp only [h, ↓reduceDIte, readPair]
        congr 1; apply Fin.ext; simp only [Fin.val_natAdd]; omega }

theorem readPair_pairEquiv {m n : Nat} (a : Transcript m) (b : Transcript n) :
    readPair (pairEquiv m n (a, b)) = (a, b) :=
  (pairEquiv m n).left_inv (a, b)

/-- Existential majority witness equivalence: Merlin can make `> t` of `2 * t` copies accept
iff `> t` of the `2 * t` random coins individually admit an accepting witness. -/
theorem exists_majority_iff {r c p : Nat} (t : Nat)
    (f : Transcript c → Transcript p → Bool) (rs : Fin r → Transcript c) :
    (∃ Y : Transcript (r * p), t < ∑ i : Fin r, if f (rs i) (readTable Y i) then 1 else 0) ↔
      t < ∑ i : Fin r, if @decide (∃ y, f (rs i) y = true) (Classical.propDecidable _) then 1 else 0 := by
  classical
  constructor
  · rintro ⟨Y, hY⟩
    refine hY.trans_le (Finset.sum_le_sum fun i _ => ?_)
    cases e : f (rs i) (readTable Y i)
    · exact Nat.zero_le _
    · have : ∃ y, f (rs i) y = true := ⟨readTable Y i, e⟩
      simp [this]
  · intro h
    let pick (i : Fin r) : Transcript p :=
      if hex : ∃ y, f (rs i) y = true then hex.choose else fun _ => false
    refine ⟨tableEquiv r p pick, h.trans_le (Finset.sum_le_sum fun i _ => ?_)⟩
    rw [readTable_tableEquiv]
    by_cases hex : ∃ y, f (rs i) y = true
    · simp [pick, hex, hex.choose_spec]
    · simp [hex]

theorem eight_ninths_six_pow (s : Nat) :
    (8 / 9 : ℝ) ^ (6 * s) ≤ (1 / 2 : ℝ) ^ s := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2) s

/-- Pure `Nat` amplification bound from error `≤ 1/3` to error `≤ 1 / 2^s` using `2 * (6 * s)`
independent majority repetitions. -/
theorem majority_error_pow_two {c : Nat} (bad : Transcript c → Prop) (s : Nat)
    (hbad : 3 * eventCount (Transcript c) bad ≤ Fintype.card (Transcript c)) :
    2 ^ s * eventCount (Fin (2 * (6 * s)) → Transcript c)
      (fun rs => 6 * s ≤ repetitionErrors bad rs) ≤
      Fintype.card (Fin (2 * (6 * s)) → Transcript c) := by
  have hm := independent_majority_failure bad (6 * s) hbad
  have hp := eight_ninths_six_pow s
  have h1 : (eventCount (Fin (2 * (6 * s)) → Transcript c)
      (fun rs => 6 * s ≤ repetitionErrors bad rs) : ℝ) ≤
      (1 / 2 : ℝ) ^ s * (Fintype.card (Transcript c) : ℝ) ^ (2 * (6 * s)) :=
    hm.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s)
  rw [show (2 : ℝ) ^ s * ((1 / 2 : ℝ) ^ s * (Fintype.card (Transcript c) : ℝ) ^ (2 * (6 * s))) =
      ((2 : ℝ) * (1 / 2 : ℝ)) ^ s * (Fintype.card (Transcript c) : ℝ) ^ (2 * (6 * s)) by
        rw [mul_pow, mul_assoc],
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow, one_mul] at h2
  have hcard : (Fintype.card (Fin (2 * (6 * s)) → Transcript c) : ℝ) =
      (Fintype.card (Transcript c) : ℝ) ^ (2 * (6 * s)) := by simp [Fintype.card_fin]
  rw [← hcard] at h2
  exact_mod_cast h2

/-- Pointwise majority amplification of an `AM` test from error `≤ 1/3` to error `≤ 1 / 2^s`. -/
theorem am_majority_amplify_pow_two {c p : Nat} (f : Transcript c → Transcript p → Bool) (s : Nat) :
    let rep := 6 * s
    let g (R : Transcript (2 * rep * c)) (Y : Transcript (2 * rep * p)) : Bool :=
      decide (rep < ∑ i : Fin (2 * rep), if f (readTable R i) (readTable Y i) then 1 else 0)
    (3 * eventCount (Transcript c) (fun r => ¬ ∃ y, f r y = true) ≤ Fintype.card (Transcript c) →
      2 ^ s * eventCount (Transcript (2 * rep * c)) (fun R => ¬ ∃ Y, g R Y = true) ≤
        Fintype.card (Transcript (2 * rep * c))) ∧
    (3 * eventCount (Transcript c) (fun r => ∃ y, f r y = true) ≤ Fintype.card (Transcript c) →
      2 ^ s * eventCount (Transcript (2 * rep * c)) (fun R => ∃ Y, g R Y = true) ≤
        Fintype.card (Transcript (2 * rep * c))) := by
  classical
  intro rep g
  let e := tableEquiv (2 * rep) c
  constructor
  · intro h
    rw [← eventCount_equiv e, ← Fintype.card_congr e]
    refine (Nat.mul_le_mul_left _ (eventCount_mono fun rs hrs => ?_)).trans
      (majority_error_pow_two (fun r => ¬ ∃ y, f r y = true) s h)
    by_contra hlt
    apply hrs
    have hlt' : repetitionErrors (fun r => ¬ ∃ y, f r y = true) rs < rep := Nat.lt_of_not_ge hlt
    obtain ⟨Y, hY⟩ := (exists_majority_iff rep f rs).mpr (by
      have htot : (∑ i : Fin (2 * rep), if @decide (∃ y, f (rs i) y = true) (Classical.propDecidable _) then 1 else 0) +
          repetitionErrors (fun r => ¬ ∃ y, f r y = true) rs = 2 * rep := by
        unfold repetitionErrors
        rw [← Finset.sum_add_distrib]
        calc _ = ∑ _i : Fin (2 * rep), (1 : Nat) := Finset.sum_congr rfl fun i _ => by
              by_cases h1 : ∃ y, f (rs i) y = true <;> simp [indicator, h1]
          _ = _ := by simp
      omega)
    exact ⟨Y, by simp only [g, e, readTable_tableEquiv, decide_eq_true_eq]; exact hY⟩
  · intro h
    rw [← eventCount_equiv e, ← Fintype.card_congr e]
    refine (Nat.mul_le_mul_left _ (eventCount_mono fun rs hrs => ?_)).trans
      (majority_error_pow_two (fun r => ∃ y, f r y = true) s h)
    obtain ⟨Y, hY⟩ := hrs
    have hgt : rep < ∑ i : Fin (2 * rep), if f (rs i) (readTable Y i) = true then 1 else 0 := by
      simp only [g, e, readTable_tableEquiv, decide_eq_true_eq] at hY; exact hY
    have hgt' := (exists_majority_iff rep f rs).mp ⟨Y, hgt⟩
    refine hgt'.le.trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases h1 : ∃ y, f (rs i) y = true <;> simp [indicator, h1]

/-- Any constant gap `eNum / eDen < 1/2` in a 2-message `AM` test amplifies via `2 * K`
independent majority repetitions to error `≤ 1/3` (using `FiniteConcentration`). -/
theorem am_constant_gap_to_third {c p eNum eDen : Nat}
    (hgap : 2 * eNum < eDen)
    (f : Transcript c → Transcript p → Bool) :
    let K := 16 * eDen ^ 2
    let g (R : Transcript (2 * K * c)) (Y : Transcript (2 * K * p)) : Bool :=
      decide (K < ∑ i : Fin (2 * K), if f (readTable R i) (readTable Y i) then 1 else 0)
    (eDen * eventCount (Transcript c) (fun r => ¬ ∃ y, f r y = true) ≤
        eNum * Fintype.card (Transcript c) →
      3 * eventCount (Transcript (2 * K * c)) (fun R => ¬ ∃ Y, g R Y = true) ≤
        Fintype.card (Transcript (2 * K * c))) ∧
    (eDen * eventCount (Transcript c) (fun r => ∃ y, f r y = true) ≤
        eNum * Fintype.card (Transcript c) →
      3 * eventCount (Transcript (2 * K * c)) (fun R => ∃ Y, g R Y = true) ≤
        Fintype.card (Transcript (2 * K * c))) := by
  classical
  intro K g
  let e := tableEquiv (2 * K) c
  let Ω := Transcript c
  let score (r : Ω) : ℝ := if ∃ y, f r y = true then 1 else 0
  have hX0 (r : Ω) : 0 ≤ score r := by dsimp [score]; split <;> norm_num
  have hX1 (r : Ω) : score r ≤ 1 := by dsimp [score]; split <;> norm_num
  have hcpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hdpos : (0 : ℝ) < eDen := by exact_mod_cast (show 0 < eDen by omega)
  let δ : ℝ := 1 / (2 * (eDen : ℝ))
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]; exact (div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ 2 * eDen by omega))
  have hexp : Real.exp (-(δ ^ 2 * ((2 * K : Nat) : ℝ) / 4)) ≤ 1 / 3 := by
    have hval : δ ^ 2 * ((2 * K : Nat) : ℝ) / 4 = 2 := by
      have hK : ((2 * K : Nat) : ℝ) = 32 * (eDen : ℝ) ^ 2 := by
        dsimp [K]; push_cast; ring
      rw [hK]; dsimp [δ]; field_simp; ring
    rw [hval, Real.exp_neg, ← one_div]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hgapR : (2 : ℝ) * eNum + 1 ≤ eDen := by exact_mod_cast (show 2 * eNum + 1 ≤ eDen by omega)
  have hmean : uniformMean score = (eventCount Ω (fun r => ∃ y, f r y = true) : ℝ) / Fintype.card Ω := by
    unfold uniformMean uniformPrior
    rw [← Finset.mul_sum, inv_mul_eq_div]
    simp only [score, eventCount, Finset.card_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : ∃ y, f r y = true <;> simp [h]
  constructor
  · intro h
    rw [← eventCount_equiv e, ← Fintype.card_congr e]
    have hμ : 1 / 2 + δ ≤ uniformMean score := by
      have hcomp := eventCount_compl (fun r : Ω => ∃ y, f r y = true)
      have hR : (eDen : ℝ) * (eventCount Ω (fun r => ¬ ∃ y, f r y = true) : ℝ) ≤
          (eNum : ℝ) * Fintype.card Ω := by exact_mod_cast h
      have hcR : (eventCount Ω (fun r => ¬ ∃ y, f r y = true) : ℝ) +
          (eventCount Ω (fun r => ∃ y, f r y = true) : ℝ) = Fintype.card Ω := by exact_mod_cast hcomp
      rw [hmean, le_div_iff₀ hcpos]
      dsimp [δ]
      have h1 : (1 / 2 + 1 / (2 * (eDen : ℝ))) * Fintype.card Ω =
          ((eDen : ℝ) + 1) / (2 * (eDen : ℝ)) * Fintype.card Ω := by field_simp
      rw [h1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have htail := uniform_mean_lower_tail score hX0 hX1 (2 * K) δ hδ0 hδ1
    have hsub : eventCount (Fin (2 * K) → Ω) (fun rs => ¬ ∃ Y, g (e rs) Y = true) ≤
        eventCount (Fin (2 * K) → Ω)
          (fun rs => δ * ((2 * K : Nat) : ℝ) ≤ ∑ i : Fin (2 * K), (uniformMean score - score (rs i))) := by
      apply eventCount_mono
      intro rs hrs
      have hle : (∑ i : Fin (2 * K), if @decide (∃ y, f (rs i) y = true) (Classical.propDecidable _) then 1 else 0) ≤ K := by
        by_contra hgt
        apply hrs
        obtain ⟨Y, hY⟩ := (exists_majority_iff K f rs).mpr (Nat.lt_of_not_ge hgt)
        exact ⟨Y, by simp only [g, e, readTable_tableEquiv, decide_eq_true_eq]; exact hY⟩
      have hsumX : ∑ i : Fin (2 * K), score (rs i) ≤ (K : ℝ) := by
        have : ∑ i : Fin (2 * K), score (rs i) =
            ((∑ i : Fin (2 * K), if @decide (∃ y, f (rs i) y = true) (Classical.propDecidable _) then 1 else 0 : Nat) : ℝ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : ∃ y, f (rs i) y = true <;> simp [score, h1]
        rw [this]; exact_mod_cast hle
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2K : ((2 * K : Nat) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith
    have hcardF : (0 : ℝ) < Fintype.card (Fin (2 * K) → Ω) := by exact_mod_cast Fintype.card_pos
    have hprob : (eventCount (Fin (2 * K) → Ω) (fun rs => ¬ ∃ Y, g (e rs) Y = true) : ℝ) /
        Fintype.card (Fin (2 * K) → Ω) ≤ 1 / 3 :=
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hcardF.le).trans htail).trans hexp
    rw [div_le_div_iff₀ hcardF (by norm_num), one_mul, mul_comm] at hprob
    exact_mod_cast hprob
  · intro h
    rw [← eventCount_equiv e, ← Fintype.card_congr e]
    have hμ : uniformMean score ≤ 1 / 2 - δ := by
      have hR : (eDen : ℝ) * (eventCount Ω (fun r => ∃ y, f r y = true) : ℝ) ≤
          (eNum : ℝ) * Fintype.card Ω := by exact_mod_cast h
      rw [hmean, div_le_iff₀ hcpos]
      dsimp [δ]
      have h1 : (1 / 2 - 1 / (2 * (eDen : ℝ))) * Fintype.card Ω =
          ((eDen : ℝ) - 1) / (2 * (eDen : ℝ)) * Fintype.card Ω := by field_simp
      rw [h1, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have htail := uniform_mean_upper_tail score hX0 hX1 (2 * K) δ hδ0 hδ1
    have hsub : eventCount (Fin (2 * K) → Ω) (fun rs => ∃ Y, g (e rs) Y = true) ≤
        eventCount (Fin (2 * K) → Ω)
          (fun rs => δ * ((2 * K : Nat) : ℝ) ≤ ∑ i : Fin (2 * K), (score (rs i) - uniformMean score)) := by
      apply eventCount_mono
      intro rs ⟨Y, hY⟩
      have hgt : K < ∑ i : Fin (2 * K), if f (rs i) (readTable Y i) = true then 1 else 0 := by
        simp only [g, e, readTable_tableEquiv, decide_eq_true_eq] at hY; exact hY
      have hgt' := (exists_majority_iff K f rs).mp ⟨Y, hgt⟩
      have hsumX : (K : ℝ) ≤ ∑ i : Fin (2 * K), score (rs i) := by
        have : ∑ i : Fin (2 * K), score (rs i) =
            ((∑ i : Fin (2 * K), if @decide (∃ y, f (rs i) y = true) (Classical.propDecidable _) then 1 else 0 : Nat) : ℝ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : ∃ y, f (rs i) y = true <;> simp [score, h1]
        rw [this]; exact_mod_cast hgt'.le
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2K : ((2 * K : Nat) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith
    have hcardF : (0 : ℝ) < Fintype.card (Fin (2 * K) → Ω) := by exact_mod_cast Fintype.card_pos
    have hprob : (eventCount (Fin (2 * K) → Ω) (fun rs => ∃ Y, g (e rs) Y = true) : ℝ) /
        Fintype.card (Fin (2 * K) → Ω) ≤ 1 / 3 :=
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hcardF.le).trans htail).trans hexp
    rw [div_le_div_iff₀ hcardF (by norm_num), one_mul, mul_comm] at hprob
    exact_mod_cast hprob

theorem ofFn_cast_transcript {m n : Nat} (h : m = n) (t : Transcript m) :
    List.ofFn t = List.ofFn (h ▸ t : Transcript n) := by
  subst h; rfl

end CountHelpers

section BabaiMoran

theorem prefix_ratio {m n a b : Nat} (h : m ≤ n) (Q : Transcript m → Prop)
    (hQ : a * eventCount (Transcript m) Q ≤ b * Fintype.card (Transcript m)) :
    a * eventCount (Transcript n) (fun R => Q (padCoinPrefix h R)) ≤
      b * Fintype.card (Transcript n) := by
  let e : (Transcript m × Transcript (n - m)) ≃ Transcript n :=
    { toFun := fun ab i => if hi : i.val < m then ab.1 ⟨i.val, hi⟩ else ab.2 ⟨i.val - m, by omega⟩
      invFun := fun t => (padCoinPrefix h t, fun j => t ⟨m + j.val, by omega⟩)
      left_inv := fun ab => Prod.ext (funext fun i => by simp [padCoinPrefix]) (funext fun j => by simp)
      right_inv := fun t => funext fun i => by
        by_cases hi : i.val < m
        · simp [padCoinPrefix, hi]
        · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
  rw [← eventCount_equiv e, ← Fintype.card_congr e]
  have heq : (fun ab : Transcript m × Transcript (n - m) => Q (padCoinPrefix h (e ab))) =
      fun ab => Q ab.1 := funext fun ab => by
    have : padCoinPrefix h (e ab) = ab.1 := congrArg Prod.fst (e.left_inv ab)
    rw [this]
  rw [heq, eventCount_pair, Fintype.card_prod]
  have hsum : (∑ x : Transcript m, eventCount (Transcript (n - m)) (fun _ => Q x)) =
      eventCount (Transcript m) Q * Fintype.card (Transcript (n - m)) := by
    classical
    simp only [eventCount, Finset.card_filter, Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : Q x <;> simp [hx]
  rw [hsum, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hQ

private theorem am_majority_verifier (V : Generator) (c p : Polynomial Nat) (K : Nat) :
    let c' : Polynomial Nat := C (2 * K) * c
    let p' : Polynomial Nat := C (2 * K) * p
    ∃ W : Generator, ∀ (w : List Bool) (R : Transcript (c'.eval w.length)) (Y : Transcript (p'.eval w.length)),
      W.generate (frame (beforeInput w R) (List.ofFn Y)) =
        [decide (K < ∑ i : Fin (2 * K),
          if decide (V.generate (frame (beforeInput w
            (AdaptiveSATBlocks.readTable (padCoinPrefix (by simp [c'] : 2 * K * c.eval w.length ≤ c'.eval w.length) R) i))
            (List.ofFn (AdaptiveSATBlocks.readTable (padCoinPrefix (by simp [p'] : 2 * K * p.eval w.length ≤ p'.eval w.length) Y) i))) = [true])
          then 1 else 0)] := by
  intro c' p'
  have hcLe (n : Nat) : 2 * K * c.eval n ≤ c'.eval n := by simp [c']
  have hpLe (n : Nat) : 2 * K * p.eval n ≤ p'.eval n := by simp [p']
  let Dom := Σ w : List Bool, Transcript (c'.eval w.length) × Transcript (p'.eval w.length)
  let src (a : Dom) := frame (beforeInput a.1 a.2.1) (List.ofFn a.2.2)
  obtain ⟨hwr, hy⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
    (r := fun a => List.ofFn a.2.2) (Writes.input src)
  obtain ⟨hw, hr⟩ := read_frame (s := src) (w := fun a => a.1)
    (r := fun a => List.ofFn a.2.1) hwr
  let Rk (_ : Dom) := 2 * K
  have h2K : Counts src Rk := Counts.constant src (2 * K)
  have hc := hw.length.eval c
  have hp := hw.length.eval p
  have hr' := prefix_writer (h2K.mul hc) (fun a => hcLe a.1.length) (fun a => a.2.1) hr
  have hy' := prefix_writer (h2K.mul hp) (fun a => hpLe a.1.length) (fun a => a.2.2) hy
  have hrow : Tests (rowInput src Rk) (fun z =>
      decide (V.generate (frame (beforeInput z.1.1
        (AdaptiveSATBlocks.readTable (padCoinPrefix (hcLe z.1.1.length) z.1.2.1) z.2))
        (List.ofFn (AdaptiveSATBlocks.readTable (padCoinPrefix (hpLe z.1.1.length) z.1.2.2) z.2))) = [true])) := by
    have col := Counts.column src Rk
    have hri := Writes.subrow (m := fun z : Rows Rk => Rk z.1) (hc.row Rk) (hr'.row Rk) (fun z => z.2) col
    have hyi := Writes.subrow (m := fun z : Rows Rk => Rk z.1) (hp.row Rk) (hy'.row Rk) (fun z => z.2) col
    exact ((((hw.row Rk).pair hri).pair hyi).map (g := V.generate) ⟨V, rfl⟩).equalWord (Writes.fixed _ [true])
  obtain ⟨W, hW⟩ := (Counts.constant src K).lt (h2K.filter
    (fun (a : Dom) (i : Fin (2 * K)) =>
      decide (V.generate (frame (beforeInput a.1
        (AdaptiveSATBlocks.readTable (padCoinPrefix (hcLe a.1.length) a.2.1) i))
        (List.ofFn (AdaptiveSATBlocks.readTable (padCoinPrefix (hpLe a.1.length) a.2.2) i))) = [true])) hrow)
  exact ⟨W, fun w R Y => hW ⟨w, R, Y⟩⟩

/-- Helper: amplify a 2-message `AM` protocol with constant gap `2 * eNum < eDen` into `InAM`. -/
theorem am_of_constant_gap {eNum eDen : Nat} (hgap : 2 * eNum < eDen) {L : List Bool → Prop}
    (V : Generator) (c p : Polynomial Nat)
    (hL : ∀ w : List Bool,
      (L w → eDen * eventCount (Transcript (c.eval w.length)) (fun r => ¬ amAccepts V c p w r) ≤
        eNum * Fintype.card (Transcript (c.eval w.length))) ∧
      (¬ L w → eDen * eventCount (Transcript (c.eval w.length)) (amAccepts V c p w) ≤
        eNum * Fintype.card (Transcript (c.eval w.length)))) :
    InAM L := by
  let K : Nat := 16 * eDen ^ 2
  let c' : Polynomial Nat := C (2 * K) * c
  let p' : Polynomial Nat := C (2 * K) * p
  have hcLe (n : Nat) : 2 * K * c.eval n ≤ c'.eval n := by simp [c']
  have hpLe (n : Nat) : 2 * K * p.eval n ≤ p'.eval n := by simp [p']
  obtain ⟨W, hW⟩ := am_majority_verifier V c p K
  refine ⟨W, c', p', fun w => ?_⟩
  let f (r : Transcript (c.eval w.length)) (y : Transcript (p.eval w.length)) : Bool :=
    decide (V.generate (frame (beforeInput w r) (List.ofFn y)) = [true])
  let g (R : Transcript (2 * K * c.eval w.length)) (Y : Transcript (2 * K * p.eval w.length)) : Bool :=
    decide (K < ∑ i : Fin (2 * K),
      if f (AdaptiveSATBlocks.readTable R i) (AdaptiveSATBlocks.readTable Y i) then 1 else 0)
  have hiff (R : Transcript (c'.eval w.length)) :
      amAccepts W c' p' w R ↔ ∃ Y, g (padCoinPrefix (hcLe w.length) R) Y = true := by
    unfold amAccepts
    rw [(prefix_onto (hpLe w.length)).exists]
    refine exists_congr fun Y => ?_
    rw [hW w R Y, List.cons.injEq]; simp [g, f]
  have hf_iff (r : Transcript (c.eval w.length)) : (∃ y, f r y = true) ↔ amAccepts V c p w r := by
    simp [f, amAccepts]
  have hamp := am_constant_gap_to_third hgap f
  constructor
  · intro hLw
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun R hR h => hR ((hiff R).mpr h))).trans ?_
    refine RandomQuery.prefix_bound (hcLe w.length) _ 3 (hamp.1 ?_)
    exact (Nat.mul_le_mul_left eDen (eventCount_mono fun r hr h => hr ((hf_iff r).mpr h))).trans ((hL w).1 hLw)
  · intro hnLw
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun R hR => (hiff R).mp hR)).trans ?_
    refine RandomQuery.prefix_bound (hcLe w.length) _ 3 (hamp.2 ?_)
    exact (Nat.mul_le_mul_left eDen (eventCount_mono fun r hr => (hf_iff r).mp hr)).trans ((hL w).2 hnLw)

private theorem amam_swap_verifier (P : AMAMProtocol) (sOff : Nat) :
    let repP : Polynomial Nat := C 6 * (P.m₁ + C sOff)
    let cTot : Polynomial Nat := P.r₁ + C 2 * repP * P.r₂
    let pTot : Polynomial Nat := P.m₁ + C 2 * repP * P.m₂
    ∃ W : Generator, ∀ (w : List Bool) (R : Transcript (cTot.eval w.length)) (Y : Transcript (pTot.eval w.length)),
      let csp := readPair (m := P.r₁.eval w.length) (n := 2 * repP.eval w.length * P.r₂.eval w.length)
        (padCoinPrefix (by simp [cTot] : P.r₁.eval w.length + 2 * repP.eval w.length * P.r₂.eval w.length ≤ cTot.eval w.length) R)
      let psp := readPair (m := P.m₁.eval w.length) (n := 2 * repP.eval w.length * P.m₂.eval w.length)
        (padCoinPrefix (by simp [pTot] : P.m₁.eval w.length + 2 * repP.eval w.length * P.m₂.eval w.length ≤ pTot.eval w.length) Y)
      W.generate (frame (beforeInput w R) (List.ofFn Y)) =
        [decide (repP.eval w.length < ∑ i : Fin (2 * repP.eval w.length),
          if decide (P.V.generate (amamWord P w csp.1 psp.1
            (AdaptiveSATBlocks.readTable csp.2 i) (AdaptiveSATBlocks.readTable psp.2 i)) = [true])
          then 1 else 0)] := by
  intro repP cTot pTot
  have hcLe (n : Nat) : P.r₁.eval n + 2 * repP.eval n * P.r₂.eval n ≤ cTot.eval n := by simp [cTot]
  have hpLe (n : Nat) : P.m₁.eval n + 2 * repP.eval n * P.m₂.eval n ≤ pTot.eval n := by simp [pTot]
  let Dom := Σ w : List Bool, Transcript (cTot.eval w.length) × Transcript (pTot.eval w.length)
  let src (a : Dom) := frame (beforeInput a.1 a.2.1) (List.ofFn a.2.2)
  obtain ⟨hwr, hy⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
    (r := fun a => List.ofFn a.2.2) (Writes.input src)
  obtain ⟨hw, hr⟩ := read_frame (s := src) (w := fun a => a.1)
    (r := fun a => List.ofFn a.2.1) hwr
  have hr₁ := hw.length.eval P.r₁
  have hm₁ := hw.length.eval P.m₁
  have hr₂ := hw.length.eval P.r₂
  have hm₂ := hw.length.eval P.m₂
  have hrep := hw.length.eval repP
  let Rk (a : Dom) := 2 * repP.eval a.1.length
  have h2rep : Counts src Rk := (Counts.constant src 2).mul hrep
  have hr' := prefix_writer (hr₁.add (h2rep.mul hr₂)) (fun a => hcLe a.1.length) (fun a => a.2.1) hr
  have hy' := prefix_writer (hm₁.add (h2rep.mul hm₂)) (fun a => hpLe a.1.length) (fun a => a.2.2) hy
  obtain ⟨ha₁, hA₂⟩ := Writes.blocks (n := fun a => 2 * repP.eval a.1.length * P.r₂.eval a.1.length) hr₁ hr'
  obtain ⟨hy₁, hY₂⟩ := Writes.blocks (n := fun a => 2 * repP.eval a.1.length * P.m₂.eval a.1.length) hm₁ hy'
  have hrow : Tests (rowInput src Rk) (fun z =>
      let csp := readPair (padCoinPrefix (hcLe z.1.1.length) z.1.2.1)
      let psp := readPair (padCoinPrefix (hpLe z.1.1.length) z.1.2.2)
      decide (P.V.generate (amamWord P z.1.1 csp.1 psp.1
        (AdaptiveSATBlocks.readTable csp.2 z.2) (AdaptiveSATBlocks.readTable psp.2 z.2)) = [true])) := by
    have col := Counts.column src Rk
    have ha₂ := Writes.subrow (m := fun z : Rows Rk => Rk z.1) (hr₂.row Rk) (hA₂.row Rk) (fun z => z.2) col
    have hy₂ := Writes.subrow (m := fun z : Rows Rk => Rk z.1) (hm₂.row Rk) (hY₂.row Rk) (fun z => z.2) col
    have hword := (hw.row Rk).pair ((ha₁.row Rk).pair ((hy₁.row Rk).pair (ha₂.pair hy₂)))
    exact (hword.map (g := P.V.generate) ⟨P.V, rfl⟩).equalWord (Writes.fixed _ [true])
  obtain ⟨W, hW⟩ := hrep.lt (Counts.filter (n := Rk) h2rep
    (fun (a : Dom) (i : Fin (Rk a)) =>
      let csp := readPair (padCoinPrefix (hcLe a.1.length) a.2.1)
      let psp := readPair (padCoinPrefix (hpLe a.1.length) a.2.2)
      decide (P.V.generate (amamWord P a.1 csp.1 psp.1
        (AdaptiveSATBlocks.readTable csp.2 i) (AdaptiveSATBlocks.readTable psp.2 i)) = [true])) hrow)
  exact ⟨W, fun w R Y => hW ⟨w, R, Y⟩⟩

/-- Babai–Moran (BM88) constant-round collapse: any `AMAM` language with constant outer gap
`2 * eNum < eDen` (and inner error `≤ 1/3`) belongs to `AM` (via inner amplification +
`MAM ⊆ AM` union bound + outer constant-gap amplification). -/
theorem amam_gap_to_am {eNum eDen : Nat} (hgap : 2 * eNum < eDen) {L : List Bool → Prop}
    (h : InAMAMGap eNum eDen L) : InAM L := by
  obtain ⟨P, hP⟩ := h
  let sOff : Nat := Nat.clog 2 (4 * eDen) + 1
  have hsOff_pow : 4 * eDen ≤ 2 ^ sOff := by
    have h1 := Nat.le_pow_clog (b := 2) (by decide) (4 * eDen)
    exact h1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  let repP : Polynomial Nat := C 6 * (P.m₁ + C sOff)
  let cTot : Polynomial Nat := P.r₁ + C 2 * repP * P.r₂
  let pTot : Polynomial Nat := P.m₁ + C 2 * repP * P.m₂
  have hcLe (n : Nat) : P.r₁.eval n + 2 * repP.eval n * P.r₂.eval n ≤ cTot.eval n := by simp [cTot]
  have hpLe (n : Nat) : P.m₁.eval n + 2 * repP.eval n * P.m₂.eval n ≤ pTot.eval n := by simp [pTot]
  obtain ⟨W, hW⟩ := amam_swap_verifier P sOff
  have hgap' : 2 * (4 * eNum + 1) < 4 * eDen := by omega
  refine am_of_constant_gap hgap' W cTot pTot fun w => ?_
  let n := w.length
  let rep := repP.eval n
  let s := P.m₁.eval n + sOff
  have hrep_eq : rep = 6 * s := by simp [rep, repP, s]
  let inner (a₁ : Transcript (P.r₁.eval n)) (y₁ : Transcript (P.m₁.eval n))
      (a₂ : Transcript (P.r₂.eval n)) (y₂ : Transcript (P.m₂.eval n)) : Bool :=
    decide (P.V.generate (amamWord P w a₁ y₁ a₂ y₂) = [true])
  let maj (a₁ : Transcript (P.r₁.eval n)) (A₂ : Transcript (2 * rep * P.r₂.eval n))
      (y₁ : Transcript (P.m₁.eval n)) (Y₂ : Transcript (2 * rep * P.m₂.eval n)) : Bool :=
    decide (rep < ∑ i : Fin (2 * rep),
      if inner a₁ y₁ (AdaptiveSATBlocks.readTable A₂ i) (AdaptiveSATBlocks.readTable Y₂ i) then 1 else 0)
  let eC := pairEquiv (P.r₁.eval n) (2 * rep * P.r₂.eval n)
  let eP := pairEquiv (P.m₁.eval n) (2 * rep * P.m₂.eval n)
  let rawAcc (r : Transcript (P.r₁.eval n + 2 * rep * P.r₂.eval n)) : Prop :=
    ∃ y₁ Y₂, maj (readPair r).1 (readPair r).2 y₁ Y₂ = true
  have hacc (R : Transcript (cTot.eval n)) :
      amAccepts W cTot pTot w R ↔ rawAcc (padCoinPrefix (hcLe n) R) := by
    unfold amAccepts rawAcc
    constructor
    · rintro ⟨Y, hY⟩
      rw [hW w R Y, List.cons.injEq] at hY
      let psp := readPair (m := P.m₁.eval n) (n := 2 * rep * P.m₂.eval n) (padCoinPrefix (hpLe n) Y)
      exact ⟨psp.1, psp.2, by
        simpa only [maj, inner, psp, rep, n, Finset.card_filter, decide_eq_true_eq] using hY.1⟩
    · rintro ⟨y₁, Y₂, h⟩
      obtain ⟨Y, hY⟩ := prefix_onto (hpLe n) (pairEquiv _ _ (y₁, Y₂))
      refine ⟨Y, ?_⟩
      rw [hW w R Y]
      change [maj (readPair (padCoinPrefix (hcLe n) R)).1 (readPair (padCoinPrefix (hcLe n) R)).2
        (readPair (padCoinPrefix (hpLe n) Y)).1 (readPair (padCoinPrefix (hpLe n) Y)).2] = [true]
      rw [hY, readPair_pairEquiv]
      exact congrArg (fun b => [b]) h
  let C₁ := Fintype.card (Transcript (P.r₁.eval n))
  let C₂ := Fintype.card (Transcript (2 * rep * P.r₂.eval n))
  have hcard : Fintype.card (Transcript (P.r₁.eval n + 2 * rep * P.r₂.eval n)) = C₁ * C₂ := by
    rw [← Fintype.card_congr eC, Fintype.card_prod]
  have hamp (a₁ : Transcript (P.r₁.eval n)) (y₁ : Transcript (P.m₁.eval n)) :=
    hrep_eq ▸ am_majority_amplify_pow_two (inner a₁ y₁) s
  have hpow_ge : 4 * eDen * 2 ^ P.m₁.eval n ≤ 2 ^ s := by
    have : 2 ^ s = 2 ^ P.m₁.eval n * 2 ^ sOff := pow_add 2 (P.m₁.eval n) sOff
    rw [this, Nat.mul_comm (2 ^ P.m₁.eval n)]
    exact Nat.mul_le_mul_right _ hsOff_pow
  have hsum_ite {α : Type} [Fintype α] (Q : α → Prop) [DecidablePred Q] (k : Nat) :
      (∑ a : α, if Q a then k else 0) = eventCount α Q * k := by
    classical
    simp only [eventCount, Finset.card_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : Q a <;> simp [h]
  constructor
  · intro hLw
    classical
    let bad₁ (a₁ : Transcript (P.r₁.eval n)) : Prop :=
      ¬ ∃ y₁, 3 * eventCount (Transcript (P.r₂.eval n)) (fun a₂ => ¬ amamInnerAccepts P w a₁ y₁ a₂) ≤
        Fintype.card (Transcript (P.r₂.eval n))
    have hb₁ : eDen * eventCount _ bad₁ ≤ eNum * C₁ := (hP w).1 hLw
    refine (Nat.mul_le_mul_left _ (eventCount_mono fun R hR h => hR ((hacc R).mpr h))).trans ?_
    refine prefix_ratio (hcLe n) (fun r => ¬ rawAcc r) ?_
    rw [← eventCount_equiv eC, ← Fintype.card_congr eC, Fintype.card_prod]
    rw [show eventCount (Transcript (P.r₁.eval n) × Transcript (2 * rep * P.r₂.eval n))
        (fun x => ¬ rawAcc (eC x)) =
        ∑ a₁, eventCount _ (fun A₂ => ¬ ∃ y₁ Y₂, maj a₁ A₂ y₁ Y₂ = true) from by
      rw [eventCount_pair]
      exact Finset.sum_congr rfl fun a₁ _ => congrArg (eventCount _) (funext fun A₂ => by
        simp [rawAcc, eC, readPair_pairEquiv])]
    have hsum : 4 * eDen * ∑ a₁, eventCount _ (fun A₂ => ¬ ∃ y₁ Y₂, maj a₁ A₂ y₁ Y₂ = true) ≤
        ∑ a₁, if bad₁ a₁ then 4 * eDen * C₂ else C₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a₁ _ => ?_
      by_cases hba : bad₁ a₁
      · rw [ite_eq_left hba]
        exact Nat.mul_le_mul_left (4 * eDen) (eventCount_le_card _)
      · rw [ite_eq_right hba]
        obtain ⟨y₁, hy₁⟩ := not_not.mp hba
        have hy₁' : 3 * eventCount _ (fun a₂ => ¬ ∃ y₂, inner a₁ y₁ a₂ y₂ = true) ≤ _ :=
          (Nat.mul_le_mul_left 3 (eventCount_mono fun a₂ h ⟨y₂, hy₂⟩ => h ⟨y₂, by simpa [inner] using hy₂⟩)).trans hy₁
        have ha := (hamp a₁ y₁).1 hy₁'
        have hmono : eventCount _ (fun A₂ => ¬ ∃ y₁' Y₂, maj a₁ A₂ y₁' Y₂ = true) ≤
            eventCount _ (fun A₂ => ¬ ∃ Y₂, maj a₁ A₂ y₁ Y₂ = true) :=
          eventCount_mono fun A₂ hA ⟨Y₂, hY₂⟩ => hA ⟨y₁, Y₂, hY₂⟩
        have h4le : 4 * eDen ≤ 2 ^ s :=
          (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hpow_ge
        exact ((Nat.mul_le_mul_left _ hmono).trans (Nat.mul_le_mul_right _ h4le)).trans ha
    refine hsum.trans ?_
    have hsplit : ∑ a₁ : Transcript (P.r₁.eval n), (if bad₁ a₁ then 4 * eDen * C₂ else C₂) ≤
        eventCount _ bad₁ * (4 * eDen * C₂) + C₁ * C₂ := by
      have : ∀ a₁, (if bad₁ a₁ then 4 * eDen * C₂ else C₂) ≤
          (if bad₁ a₁ then 4 * eDen * C₂ else 0) + C₂ := fun a₁ => by split <;> omega
      refine (Finset.sum_le_sum fun a₁ _ => this a₁).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum_ite]
    refine hsplit.trans ?_
    have h1 : eventCount _ bad₁ * (4 * eDen * C₂) ≤ 4 * eNum * (C₁ * C₂) := by
      have := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right C₂ hb₁)
      linarith
    linarith
  · intro hnLw
    classical
    let bad₁ (a₁ : Transcript (P.r₁.eval n)) : Prop :=
      ∃ y₁, Fintype.card (Transcript (P.r₂.eval n)) <
        3 * eventCount (Transcript (P.r₂.eval n)) (amamInnerAccepts P w a₁ y₁)
    have hb₁ : eDen * eventCount _ bad₁ ≤ eNum * C₁ := (hP w).2 hnLw
    refine (Nat.mul_le_mul_left _ (eventCount_mono fun R hR => (hacc R).mp hR)).trans ?_
    refine prefix_ratio (hcLe n) rawAcc ?_
    rw [← eventCount_equiv eC, ← Fintype.card_congr eC, Fintype.card_prod]
    rw [show eventCount (Transcript (P.r₁.eval n) × Transcript (2 * rep * P.r₂.eval n))
        (fun x => rawAcc (eC x)) =
        ∑ a₁, eventCount _ (fun A₂ => ∃ y₁ Y₂, maj a₁ A₂ y₁ Y₂ = true) from by
      rw [eventCount_pair]
      exact Finset.sum_congr rfl fun a₁ _ => congrArg (eventCount _) (funext fun A₂ => by
        simp [rawAcc, eC, readPair_pairEquiv])]
    have hsum : 4 * eDen * ∑ a₁, eventCount _ (fun A₂ => ∃ y₁ Y₂, maj a₁ A₂ y₁ Y₂ = true) ≤
        ∑ a₁, if bad₁ a₁ then 4 * eDen * C₂ else C₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a₁ _ => ?_
      by_cases hba : bad₁ a₁
      · rw [ite_eq_left hba]
        exact Nat.mul_le_mul_left (4 * eDen) (eventCount_le_card _)
      · rw [ite_eq_right hba]
        have hunion : eventCount _ (fun A₂ => ∃ y₁ Y₂, maj a₁ A₂ y₁ Y₂ = true) ≤
            ∑ y₁ : Transcript (P.m₁.eval n), eventCount _ (fun A₂ => ∃ Y₂, maj a₁ A₂ y₁ Y₂ = true) :=
          eventCount_union_fin _
        have heach (y₁ : Transcript (P.m₁.eval n)) :
            2 ^ s * eventCount _ (fun A₂ => ∃ Y₂, maj a₁ A₂ y₁ Y₂ = true) ≤ C₂ := by
          apply (hamp a₁ y₁).2
          have hle : 3 * eventCount _ (amamInnerAccepts P w a₁ y₁) ≤ _ :=
            Nat.le_of_not_lt fun hgt => hba ⟨y₁, hgt⟩
          exact (Nat.mul_le_mul_left 3 (eventCount_mono fun a₂ ⟨y₂, hy₂⟩ => ⟨y₂, by simpa [inner] using hy₂⟩)).trans hle
        have htot : 2 ^ s * eventCount _ (fun A₂ => ∃ y₁ Y₂, maj a₁ A₂ y₁ Y₂ = true) ≤
            2 ^ P.m₁.eval n * C₂ := by
          refine (Nat.mul_le_mul_left _ hunion).trans ?_
          rw [Finset.mul_sum]
          exact (Finset.sum_le_sum fun y₁ _ => heach y₁).trans_eq (by
            simp [Finset.sum_const, Finset.card_univ, Transcript])
        have hmul' : 2 ^ P.m₁.eval n * (4 * eDen * eventCount _ (fun A₂ => ∃ y₁ Y₂, maj a₁ A₂ y₁ Y₂ = true)) ≤
            2 ^ P.m₁.eval n * C₂ := by
          calc _ = 4 * eDen * 2 ^ P.m₁.eval n * eventCount _ (fun A₂ => ∃ y₁ Y₂, maj a₁ A₂ y₁ Y₂ = true) := by ring
            _ ≤ 2 ^ s * eventCount _ (fun A₂ => ∃ y₁ Y₂, maj a₁ A₂ y₁ Y₂ = true) :=
                Nat.mul_le_mul_right _ hpow_ge
            _ ≤ 2 ^ P.m₁.eval n * C₂ := htot
        exact Nat.le_of_mul_le_mul_left hmul' (Nat.two_pow_pos _)
    refine hsum.trans ?_
    have hsplit : ∑ a₁ : Transcript (P.r₁.eval n), (if bad₁ a₁ then 4 * eDen * C₂ else C₂) ≤
        eventCount _ bad₁ * (4 * eDen * C₂) + C₁ * C₂ := by
      have : ∀ a₁, (if bad₁ a₁ then 4 * eDen * C₂ else C₂) ≤
          (if bad₁ a₁ then 4 * eDen * C₂ else 0) + C₂ := fun a₁ => by split <;> omega
      refine (Finset.sum_le_sum fun a₁ _ => this a₁).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum_ite]
    refine hsplit.trans ?_
    have h1 : eventCount _ bad₁ * (4 * eDen * C₂) ≤ 4 * eNum * (C₁ * C₂) := by
      have := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right C₂ hb₁)
      linarith
    linarith

/-- Standard Babai–Moran collapse: `AMAM ⊆ AM` (BM88). -/
theorem amam_subset_am {L : List Bool → Prop} (h : InAMAM L) : InAM L :=
  amam_gap_to_am (by decide : 2 * 1 < 3) h

/-- Convert a real-valued `InAMAMGap` bound stated via `eNum / eDen` and inner error `η ≤ 1/3`
into `InAMAMGap eNum eDen`. -/
theorem amam_value_to_gap {eNum eDen : Nat} {L : List Bool → Prop}
    (h : InAMAMValue eNum eDen L) :
    InAMAMGap (3 * eNum) eDen L := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P, fun w => ?_⟩
  let C₁ := Fintype.card (Transcript (P.r₁.eval w.length))
  let C₂ := Fintype.card (Transcript (P.r₂.eval w.length))
  have hc1 : (0 : ℝ) < C₁ := by exact_mod_cast Fintype.card_pos (α := Transcript (P.r₁.eval w.length))
  have hc2 : (0 : ℝ) < C₂ := by exact_mod_cast Fintype.card_pos (α := Transcript (P.r₂.eval w.length))
  by_cases hd0 : eDen = 0
  · subst hd0
    have h1 (hLw : L w) : 0 ≤ 3 * eNum * 0 := Nat.zero_le _
    simp
  have hdp : (0 : ℝ) < eDen := by exact_mod_cast Nat.pos_of_ne_zero hd0
  constructor
  · intro hLw
    have hv := (hP w).1 hLw
    classical
    let bad (a₁ : Transcript (P.r₁.eval w.length)) : Prop :=
      ¬ ∃ y₁, 3 * eventCount (Transcript (P.r₂.eval w.length))
        (fun a₂ => ¬ amamInnerAccepts P w a₁ y₁ a₂) ≤ C₂
    have hle1 (a₁ : Transcript (P.r₁.eval w.length)) : amamBestInner P w a₁ ≤ 1 := by
      refine Finset.sup'_le _ _ fun y₁ _ => ?_
      unfold amamInnerProb
      exact (div_le_one hc2).mpr (by exact_mod_cast eventCount_le_card _)
    have hbad_le (a₁ : Transcript (P.r₁.eval w.length)) (hb : bad a₁) :
        amamBestInner P w a₁ ≤ 2 / 3 := by
      refine Finset.sup'_le _ _ fun y₁ _ => ?_
      have hgt : C₂ < 3 * eventCount _ (fun a₂ => ¬ amamInnerAccepts P w a₁ y₁ a₂) :=
        Nat.lt_of_not_ge fun hle => hb ⟨y₁, hle⟩
      have hcomp := eventCount_compl (amamInnerAccepts P w a₁ y₁)
      have hR : 3 * (eventCount _ (amamInnerAccepts P w a₁ y₁) : ℝ) < 2 * (C₂ : ℝ) := by
        exact_mod_cast (show 3 * eventCount _ (amamInnerAccepts P w a₁ y₁) < 2 * C₂ by omega)
      unfold amamInnerProb
      rw [div_le_div_iff₀ hc2 (by norm_num)]; linarith
    have hsum : ∑ a₁, amamBestInner P w a₁ ≤ (C₁ : ℝ) - (1 / 3 : ℝ) * (eventCount _ bad : ℝ) := by
      have hpt (a₁ : Transcript (P.r₁.eval w.length)) :
          amamBestInner P w a₁ ≤ 1 - (if bad a₁ then (1 / 3 : ℝ) else 0) := by
        by_cases hb : bad a₁
        · rw [ite_eq_left hb]; linarith [hbad_le a₁ hb]
        · rw [ite_eq_right hb]; linarith [hle1 a₁]
      refine (Finset.sum_le_sum fun a₁ _ => hpt a₁).trans ?_
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have : ∑ a₁, (if bad a₁ then (1 / 3 : ℝ) else 0) = (1 / 3 : ℝ) * (eventCount _ bad : ℝ) := by
        simp only [eventCount, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a₁ _ => by split <;> ring
      rw [this]
    unfold amamValue at hv
    have hv' := (le_div_iff₀ hc1).mp hv
    have hR : (eDen : ℝ) * (eventCount _ bad : ℝ) ≤ (3 * (eNum : ℝ)) * (C₁ : ℝ) := by
      have : (eventCount _ bad : ℝ) ≤ 3 * ((eNum : ℝ) / (eDen : ℝ)) * (C₁ : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_left this hdp.le
      have heq : (eDen : ℝ) * (3 * ((eNum : ℝ) / (eDen : ℝ)) * (C₁ : ℝ)) =
          3 * (eNum : ℝ) * (C₁ : ℝ) := by field_simp [hdp.ne']
      linarith
    exact_mod_cast (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hR :
      ((eDen * eventCount _ bad : Nat) : ℝ) ≤ ((3 * eNum * C₁ : Nat) : ℝ))
  · intro hnLw
    have hv := (hP w).2 hnLw
    classical
    let bad (a₁ : Transcript (P.r₁.eval w.length)) : Prop :=
      ∃ y₁, C₂ < 3 * eventCount (Transcript (P.r₂.eval w.length)) (amamInnerAccepts P w a₁ y₁)
    have hge0 (a₁ : Transcript (P.r₁.eval w.length)) : 0 ≤ amamBestInner P w a₁ :=
      le_trans (div_nonneg (Nat.cast_nonneg _) hc2.le)
        (Finset.le_sup' (f := fun y₁ => amamInnerProb P w a₁ y₁) (Finset.mem_univ (fun _ => false)))
    have hbad_ge (a₁ : Transcript (P.r₁.eval w.length)) (hb : bad a₁) :
        1 / 3 ≤ amamBestInner P w a₁ := by
      obtain ⟨y₁, hy₁⟩ := hb
      refine le_trans ?_ (Finset.le_sup' (f := fun y => amamInnerProb P w a₁ y) (Finset.mem_univ y₁))
      unfold amamInnerProb
      rw [div_le_div_iff₀ (by norm_num) hc2]
      exact_mod_cast (by linarith [hy₁] : 1 * C₂ ≤ eventCount _ (amamInnerAccepts P w a₁ y₁) * 3)
    have hsum : (1 / 3 : ℝ) * (eventCount _ bad : ℝ) ≤ ∑ a₁, amamBestInner P w a₁ := by
      have hpt (a₁ : Transcript (P.r₁.eval w.length)) :
          (if bad a₁ then (1 / 3 : ℝ) else 0) ≤ amamBestInner P w a₁ := by
        by_cases hb : bad a₁
        · rw [ite_eq_left hb]; exact hbad_ge a₁ hb
        · rw [ite_eq_right hb]; exact hge0 a₁
      refine le_trans ?_ (Finset.sum_le_sum fun a₁ _ => hpt a₁)
      apply le_of_eq
      simp only [eventCount, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a₁ _ => by split <;> ring
    unfold amamValue at hv
    have hv' := (div_le_iff₀ hc1).mp hv
    have hR : (eDen : ℝ) * (eventCount _ bad : ℝ) ≤ 3 * (eNum : ℝ) * (C₁ : ℝ) := by
      have : (eventCount _ bad : ℝ) ≤ 3 * ((eNum : ℝ) / (eDen : ℝ)) * (C₁ : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_left this hdp.le
      have heq : (eDen : ℝ) * (3 * ((eNum : ℝ) / (eDen : ℝ)) * (C₁ : ℝ)) =
          3 * (eNum : ℝ) * (C₁ : ℝ) := by field_simp [hdp.ne']
      linarith
    exact_mod_cast (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hR :
      ((eDen * eventCount _ bad : Nat) : ℝ) ≤ ((3 * eNum * C₁ : Nat) : ℝ))

private def allWordsLen : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allWordsLen k).flatMap fun w => [false :: w, true :: w]

private theorem mem_allWordsLen (k : Nat) (w : List Bool) :
    w ∈ allWordsLen k ↔ w.length = k := by
  induction k generalizing w with
  | zero => cases w <;> simp [allWordsLen]
  | succ k ih =>
    simp only [allWordsLen, List.mem_flatMap, ih, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨u, hu, rfl | rfl⟩ <;> simp [hu]
    · intro h
      cases w with
      | nil => simp at h
      | cons b u =>
        exact ⟨u, by simpa using h, by cases b <;> simp⟩

private def allWordsLt : Nat → List (List Bool)
  | 0 => []
  | k + 1 => allWordsLt k ++ allWordsLen k

private theorem mem_allWordsLt (k : Nat) (w : List Bool) :
    w ∈ allWordsLt k ↔ w.length < k := by
  induction k with
  | zero => simp [allWordsLt]
  | succ k ih => simp [allWordsLt, ih, mem_allWordsLen]; omega

/-- Every language on inputs strictly shorter than `cut` is decidable by a finite lookup table
(`Tests id`). -/
theorem tests_finite_prefix (L : List Bool → Prop) (cut : Nat) :
    Tests (id : List Bool → List Bool)
      (fun w => @decide (w.length < cut ∧ L w) (Classical.propDecidable _)) := by
  classical
  have hmem (xs : List (List Bool)) :
      Tests (id : List Bool → List Bool) (fun w => xs.any (fun u => decide (u = w))) := by
    induction xs with
    | nil => exact (Tests.fixed id false).same fun _ => rfl
    | cons u us ih =>
      exact ((Writes.fixed id u).equalWord (Writes.input id) |>.or ih).same fun w => by
        simp
  let good := (allWordsLt cut).filter (fun w => decide (L w))
  refine (hmem good).same fun w => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [good, List.any_eq_true, List.mem_filter, mem_allWordsLt, decide_eq_true_eq]
  constructor
  · rintro ⟨u, ⟨hl, hLu⟩, rfl⟩; exact ⟨hl, hLu⟩
  · rintro ⟨hl, hLw⟩; exact ⟨w, ⟨hl, hLw⟩, rfl⟩

/-- Patch finitely many short inputs (`< cut`) of an eventual `AM` protocol into a full `InAM`
protocol using a finite lookup table. -/
theorem am_of_eventually {L : List Bool → Prop} (cut : Nat) (K : List Bool → Prop)
    (hK : InAM K) (hagree : ∀ w : List Bool, cut ≤ w.length → (L w ↔ K w)) :
    InAM L := by
  classical
  obtain ⟨V, c, p, hVK⟩ := hK
  let Dom := Σ w : List Bool, Transcript (c.eval w.length) × Transcript (p.eval w.length)
  let src (a : Dom) := frame (beforeInput a.1 a.2.1) (List.ofFn a.2.2)
  obtain ⟨hwr, hy⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
    (r := fun a => List.ofFn a.2.2) (Writes.input src)
  obtain ⟨hw, _⟩ := read_frame (s := src) (w := fun a => a.1)
    (r := fun a => List.ofFn a.2.1) hwr
  have hshort : Tests src (fun a => decide (a.1.length < cut)) :=
    hw.length.lt (Counts.constant src cut)
  have htab : Tests src (fun a => @decide (a.1.length < cut ∧ L a.1) (Classical.propDecidable _)) :=
    (tests_finite_prefix L cut).pull (fun a : Dom => a.1) hw
  have hbig : Tests src (fun a => decide (V.generate (src a) = [true])) :=
    ((Writes.input src).map (g := V.generate) ⟨V, rfl⟩).equalWord (Writes.fixed _ [true])
  obtain ⟨W, hW⟩ := hshort.cond htab hbig
  refine ⟨W, c, p, fun w => ?_⟩
  have hacc (r : Transcript (c.eval w.length)) :
      amAccepts W c p w r ↔ if w.length < cut then L w else amAccepts V c p w r := by
    unfold amAccepts
    by_cases hs : w.length < cut
    · rw [ite_eq_left hs]
      constructor
      · rintro ⟨y, hy⟩
        have e := hW ⟨w, r, y⟩
        simp only [src, decide_eq_true hs, ↓reduceIte] at e
        rw [e, List.cons.injEq] at hy
        exact ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp hy.1).2
      · intro hLw
        refine ⟨fun _ => false, ?_⟩
        have e := hW ⟨w, r, fun _ => false⟩
        simp only [src, decide_eq_true hs, ↓reduceIte] at e
        rw [e]
        exact congrArg (· :: []) ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨hs, hLw⟩)
    · rw [ite_eq_right hs]
      refine exists_congr fun y => ?_
      have e := hW ⟨w, r, y⟩
      simp only [src, decide_eq_false hs, Bool.false_eq_true, ↓reduceIte] at e
      rw [e, List.cons.injEq]; simp
  by_cases hs : w.length < cut
  · constructor
    · intro hLw
      have : (fun r => ¬ amAccepts W c p w r) = fun _ => False :=
        funext fun r => propext (iff_false_intro (not_not.mpr ((hacc r).mpr (by simpa [hs]))))
      rw [this]; simp [eventCount]
    · intro hnLw
      have : amAccepts W c p w = fun _ => False :=
        funext fun r => propext (iff_false_intro fun h => hnLw (by simpa [hs] using (hacc r).mp h))
      rw [this]; simp [eventCount]
  · have hge : cut ≤ w.length := Nat.le_of_not_lt hs
    have heq : amAccepts W c p w = amAccepts V c p w :=
      funext fun r => propext (by simpa [hs] using hacc r)
    rw [heq, hagree w hge]
    exact hVK w

end BabaiMoran

end NPOracle.LocalCert
