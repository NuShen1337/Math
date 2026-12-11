import Theoretical.WeakList.WeakListRoots
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Polynomial

namespace NPOracle.WeakList

open Polynomial

section BivarBasic

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem bivarToPoly_coeff {K L : Nat} (P : Bivar F K L) (k : Nat) :
    (bivarToPoly P).coeff k = if hk : k < L then bivarColPoly P ⟨k, hk⟩ else 0 := by
  unfold bivarToPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < L
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hne; exact ite_eq_right fun e => hne (Fin.ext e.symm)
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right fun (e : k = j.val) => hk (e ▸ j.isLt)

omit [DecidableEq F] in
theorem bivarToPoly_coeff_coeff {K L : Nat} (P : Bivar F K L) (k i : Nat) :
    ((bivarToPoly P).coeff k).coeff i =
      if hi : i < K then if hk : k < L then P ⟨i, hi⟩ ⟨k, hk⟩ else 0 else 0 := by
  rw [bivarToPoly_coeff]
  by_cases hk : k < L
  · rw [dite_eq_left hk]; unfold bivarColPoly; rw [vecToPoly_coeff]
    by_cases hi : i < K <;> simp [hi, hk]
  · rw [dite_eq_right hk, coeff_zero]
    by_cases hi : i < K <;> simp [hi, hk]

omit [DecidableEq F] in
theorem bivarToPoly_eq_zero_iff {K L : Nat} (P : Bivar F K L) :
    bivarToPoly P = 0 ↔ ∀ (i : Fin K) (j : Fin L), P i j = 0 := by
  constructor
  · intro h i j
    have hc := congrArg (fun g : (F[X])[X] => (g.coeff j.val).coeff i.val) h
    simpa [bivarToPoly_coeff_coeff, i.isLt, j.isLt] using hc
  · intro h
    ext k i
    rw [bivarToPoly_coeff_coeff, coeff_zero, coeff_zero]
    by_cases hi : i < K
    · rw [dite_eq_left hi]
      by_cases hk : k < L
      · rw [dite_eq_left hk]; exact h ⟨i, hi⟩ ⟨k, hk⟩
      · exact dite_eq_right hk
    · exact dite_eq_right hi

omit [DecidableEq F] in
theorem vecToPoly_inj {M : Nat} {p q : Fin M → F} (h : vecToPoly p = vecToPoly q) : p = q := by
  funext i
  have hc := congrArg (fun f : F[X] => f.coeff i.val) h
  simpa [vecToPoly_coeff, i.isLt] using hc

omit [DecidableEq F] in
theorem bivarToPoly_eval_eval {K L : Nat} (P : Bivar F K L) (h : F[X]) (t : F) :
    ((bivarToPoly P).eval h).eval t =
      ((bivarToPoly P).map (evalRingHom t)).eval (h.eval t) := by
  unfold bivarToPoly
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, coe_evalRingHom]

theorem bivarToPoly_eval_natDegree_le {K L w W : Nat} {P : Bivar F K L}
    (hsupp : WeightedSupported w W P) {h : F[X]} (hh : h.natDegree ≤ w) :
    ((bivarToPoly P).eval h).natDegree ≤ W := by
  unfold bivarToPoly
  rw [eval_finsetSum]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  by_cases hcol : bivarColPoly P j = 0
  · simp [hcol]
  · have hdegc : (bivarColPoly P j).natDegree + w * j.val ≤ W := by
      have hne : (bivarColPoly P j).coeff (bivarColPoly P j).natDegree ≠ 0 :=
        leadingCoeff_ne_zero.mpr hcol
      unfold bivarColPoly at hne ⊢
      rw [vecToPoly_coeff] at hne
      by_cases hi : (vecToPoly fun i => P i j).natDegree < K
      · rw [dite_eq_left hi] at hne
        exact hsupp ⟨_, hi⟩ j hne
      · rw [dite_eq_right hi] at hne; exact (hne rfl).elim
    calc (bivarColPoly P j * h ^ j.val).natDegree
        ≤ (bivarColPoly P j).natDegree + (h ^ j.val).natDegree := natDegree_mul_le
      _ ≤ (bivarColPoly P j).natDegree + j.val * h.natDegree :=
          Nat.add_le_add_left natDegree_pow_le _
      _ ≤ (bivarColPoly P j).natDegree + j.val * w :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _
      _ ≤ W := by rw [Nat.mul_comm] at hdegc; exact hdegc

/-- Sudan vanishing lemma: a weighted-degree `≤ W` bivariate polynomial agreeing with a
degree-`≤ D` polynomial `h` on strictly more than `W` distinct points vanishes along `Y = h(T)`. -/
theorem sudan_vanishing {K L D W : Nat} {P : Bivar F K L}
    (hsupp : WeightedSupported D W P) {h : F[X]} (hh : h.natDegree ≤ D)
    {S : Finset F} (hcard : W < S.card)
    (hvan : ∀ t ∈ S, ((bivarToPoly P).map (evalRingHom t)).eval (h.eval t) = 0) :
    (bivarToPoly P).eval h = 0 := by
  by_contra hne
  have hsub : S ⊆ ((bivarToPoly P).eval h).roots.toFinset := fun t ht => by
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, bivarToPoly_eval_eval]
    exact hvan t ht
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le ((bivarToPoly P).eval h).roots
  have h3 := card_roots' ((bivarToPoly P).eval h)
  have h4 := bivarToPoly_eval_natDegree_le hsupp hh
  omega

/-- A nonzero `Bivar F K L` has at most `L - 1` polynomial roots `h ∈ F[X]`. -/
theorem sudan_root_card_le {K L : Nat} {P : Bivar F K L} (hP : bivarToPoly P ≠ 0)
    (S : Finset F[X]) (hS : ∀ h ∈ S, (bivarToPoly P).eval h = 0) :
    S.card ≤ L - 1 := by
  have hL : 0 < L := by
    by_contra hz
    have h0 : L = 0 := by omega
    subst h0
    apply hP
    exact (bivarToPoly_eq_zero_iff P).mpr fun _ j => Fin.elim0 j
  have hsub : S ⊆ (bivarToPoly P).roots.toFinset := fun h hh =>
    Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (hS h hh))
  have hdeg : (bivarToPoly P).natDegree ≤ L - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [bivarToPoly_coeff, dite_eq_right (by omega)]
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le (bivarToPoly P).roots
  have h3 := card_roots' (bivarToPoly P)
  omega

theorem bivarEvalY_spec {K L : Nat} (P : Bivar F K L) (b : F) :
    vecToPoly (bivarEvalY (RingOps.ofField F) P b) = (bivarToPoly P).eval (C b) := by
  ext i
  rw [vecToPoly_coeff]
  unfold bivarEvalY
  by_cases hi : i < K
  · rw [dite_eq_left hi, polyEval_ofField]
    unfold vecToPoly bivarToPoly
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, finsetSum_coeff,
      ← C_pow, coeff_mul_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold bivarColPoly
    rw [vecToPoly_coeff, dite_eq_left hi]
  · rw [dite_eq_right hi]
    unfold bivarToPoly
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, finsetSum_coeff,
      ← C_pow, coeff_mul_C]
    symm; refine Finset.sum_eq_zero fun j _ => ?_
    unfold bivarColPoly
    rw [vecToPoly_coeff, dite_eq_right hi, zero_mul]

theorem bivarMinT_le {K L : Nat} (P : Bivar F K L) :
    bivarMinT (RingOps.ofField F) P ≤ K :=
  findFirst_le _

theorem bivarMinT_lt_iff {K L : Nat} (P : Bivar F K L) :
    bivarMinT (RingOps.ofField F) P < K ↔ bivarToPoly P ≠ 0 := by
  unfold bivarMinT
  rw [findFirst_lt_iff]
  constructor
  · rintro ⟨i, hi⟩ hz
    have hlt := of_decide_eq_true hi
    have hne := findFirst_spec _ hlt
    simp only [RingOps.ofField, Bool.not_eq_true', decide_eq_false_iff_not] at hne
    exact hne ((bivarToPoly_eq_zero_iff P).mp hz i ⟨firstNonzero (RingOps.ofField F) (P i), hlt⟩)
  · intro hne
    have hex : ∃ (i : Fin K) (j : Fin L), P i j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne ((bivarToPoly_eq_zero_iff P).mpr hall)
    obtain ⟨i, j, hij⟩ := hex
    refine ⟨i, decide_eq_true ((findFirst_lt_iff _).mpr ⟨j, ?_⟩)⟩
    simp [RingOps.ofField, hij]

theorem bivarMinT_before {K L : Nat} (P : Bivar F K L) (i : Fin K)
    (hi : i.val < bivarMinT (RingOps.ofField F) P) (j : Fin L) : P i j = 0 := by
  have hb := findFirst_before (fun r : Fin K => decide (firstNonzero (RingOps.ofField F) (P r) < L)) i hi
  by_contra hij
  have hlt : firstNonzero (RingOps.ofField F) (P i) < L :=
    (findFirst_lt_iff _).mpr ⟨j, by simp [RingOps.ofField, hij]⟩
  rw [decide_eq_true hlt] at hb
  cases hb

theorem bivarStripT_spec {K L w W : Nat} (P : Bivar F K L) :
    let e := bivarMinT (RingOps.ofField F) P
    let Q := bivarStripT (RingOps.ofField F) P
    bivarToPoly P = C (X ^ e) * bivarToPoly Q ∧
    (WeightedSupported w W P → WeightedSupported w W Q) ∧
    (bivarToPoly P ≠ 0 → vecToPoly (bivarConstT (RingOps.ofField F) Q) ≠ 0) ∧
    (bivarToPoly P ≠ 0 → bivarMinT (RingOps.ofField F) Q = 0) := by
  set e := bivarMinT (RingOps.ofField F) P
  set Q := bivarStripT (RingOps.ofField F) P
  have hQ_def : ∀ (i : Fin K) (j : Fin L),
      Q i j = if hi : i.val + e < K then P ⟨i.val + e, hi⟩ j else 0 := fun _ _ => rfl
  have hmul : bivarToPoly P = C (X ^ e) * bivarToPoly Q := by
    ext k i
    rw [coeff_C_mul, coeff_X_pow_mul', bivarToPoly_coeff_coeff]
    by_cases hei : e ≤ i
    · rw [ite_eq_left hei, bivarToPoly_coeff_coeff]
      by_cases hiK : i < K
      · rw [dite_eq_left hiK, dite_eq_left (show i - e < K by omega)]
        by_cases hk : k < L
        · rw [dite_eq_left hk, dite_eq_left hk, hQ_def, dite_eq_left (by dsimp only; omega)]
          exact congrFun (congrArg P (Fin.ext (by dsimp only; omega))) _
        · rw [dite_eq_right hk, dite_eq_right hk]
      · rw [dite_eq_right hiK]
        by_cases hsub : i - e < K
        · rw [dite_eq_left hsub]
          by_cases hk : k < L
          · rw [dite_eq_left hk, hQ_def, dite_eq_right (by dsimp only; omega)]
          · rw [dite_eq_right hk]
        · rw [dite_eq_right hsub]
    · rw [ite_eq_right hei]
      by_cases hiK : i < K
      · rw [dite_eq_left hiK]
        by_cases hk : k < L
        · rw [dite_eq_left hk]; exact bivarMinT_before P ⟨i, hiK⟩ (by change i < e; omega) ⟨k, hk⟩
        · exact dite_eq_right hk
      · exact dite_eq_right hiK
  have hsupp : WeightedSupported w W P → WeightedSupported w W Q := by
    intro h i j hij
    rw [hQ_def] at hij
    by_cases hlt : i.val + e < K
    · rw [dite_eq_left hlt] at hij
      have := h ⟨i.val + e, hlt⟩ j hij
      dsimp only at this; omega
    · rw [dite_eq_right hlt] at hij; exact (hij rfl).elim
  have hconst : bivarToPoly P ≠ 0 → vecToPoly (bivarConstT (RingOps.ofField F) Q) ≠ 0 := by
    intro hne hz
    have heK : e < K := (bivarMinT_lt_iff P).mpr hne
    have hs := of_decide_eq_true (findFirst_spec _ heK)
    have hfn := findFirst_spec _ hs
    simp only [RingOps.ofField, Bool.not_eq_true', decide_eq_false_iff_not] at hfn
    set j := firstNonzero (RingOps.ofField F) (P ⟨e, heK⟩)
    have hc := congrArg (fun f : F[X] => f.coeff j) hz
    have hjs : j < L := hs
    rw [vecToPoly_coeff, dite_eq_left hjs, coeff_zero] at hc
    unfold bivarConstT at hc
    rw [dite_eq_left (show 0 < K by omega), hQ_def, dite_eq_left (by dsimp only; omega)] at hc
    have hfe : (⟨0 + e, by omega⟩ : Fin K) = ⟨e, heK⟩ := Fin.ext (Nat.zero_add e)
    rw [hfe] at hc
    exact hfn hc
  have hmin : bivarToPoly P ≠ 0 → bivarMinT (RingOps.ofField F) Q = 0 := by
    intro hne
    have heK : e < K := (bivarMinT_lt_iff P).mpr hne
    have hK : 0 < K := by omega
    have hne0 := hconst hne
    have hex : ∃ j : Fin L, Q ⟨0, hK⟩ j ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne0; ext k; rw [vecToPoly_coeff, coeff_zero]
      by_cases hk : k < L
      · rw [dite_eq_left hk]; unfold bivarConstT; rw [dite_eq_left hK]; exact hall ⟨k, hk⟩
      · exact dite_eq_right hk
    obtain ⟨j, hj⟩ := hex
    have h0 : decide (firstNonzero (RingOps.ofField F) (Q ⟨0, hK⟩) < L) = true :=
      decide_eq_true ((findFirst_lt_iff _).mpr ⟨j, by simp [RingOps.ofField, hj]⟩)
    have := (findFirst_eq_iff (fun r : Fin K => decide (firstNonzero (RingOps.ofField F) (Q r) < L)) ⟨0, hK⟩).mpr
      ⟨h0, fun r hi => by dsimp only at hi; omega⟩
    exact this
  exact ⟨hmul, hsupp, hconst, hmin⟩

end BivarBasic

section BivarShift

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
private theorem coeff_lin_shift_pow (b : F) (j k : Nat) :
    ((C (C b) + C (X : F[X]) * (X : (F[X])[X])) ^ j).coeff k =
      if k ≤ j then C ((j.choose k : F) * b ^ (j - k)) * (X : F[X]) ^ k else 0 := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero, coeff_one]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  | succ j ih =>
    cases k with
    | zero =>
      rw [pow_succ', add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul_zero,
        mul_zero, add_zero, ih 0]
      simp [pow_succ']
    | succ k =>
      rw [pow_succ', add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul,
        ih (k + 1), ih k]
      by_cases hk1 : k + 1 ≤ j
      · have hk : k ≤ j := by omega
        have hks : k + 1 ≤ j + 1 := by omega
        rw [ite_eq_left hk1, ite_eq_left hk, ite_eq_left hks, Nat.choose_succ_succ,
          Nat.cast_add, add_mul, C_add, add_mul,
          show j + 1 - (k + 1) = j - k by omega,
          show j - k = (j - (k + 1)) + 1 by omega, pow_succ' b]
        simp only [C_mul, pow_succ' (X : F[X]), Nat.succ_eq_add_one]
        ring
      · rw [ite_eq_right hk1, mul_zero, zero_add]
        by_cases hk : k ≤ j
        · have hkj : k = j := by omega
          subst hkj
          simp [pow_succ']
        · rw [ite_eq_right hk, mul_zero, ite_eq_right (by omega)]

omit [DecidableEq F] in
private theorem coeff_C_add_X_pow (b : F) (j k : Nat) :
    ((C b + (X : F[X])) ^ j).coeff k =
      if k ≤ j then (j.choose k : F) * b ^ (j - k) else 0 := by
  have h := congrArg (fun p : F[X] => p.eval 1) (coeff_lin_shift_pow b j k)
  have hl : (((C (C b) + C (X : F[X]) * (X : (F[X])[X])) ^ j).coeff k).eval 1 =
      ((C b + (X : F[X])) ^ j).coeff k := by
    rw [← coe_evalRingHom, ← coeff_map, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
      map_C, map_C, map_X, coe_evalRingHom, eval_C, eval_X, C_1, one_mul]
  rw [hl] at h
  rw [h]
  by_cases hk : k ≤ j
  · simp [hk]
  · simp [hk]

theorem bivarShift_spec {K L w W : Nat} {P : Bivar F K L}
    (hsupp : WeightedSupported w W P) (hw : 1 ≤ w) (hWK : W < K) (b : F) :
    WeightedSupported (w - 1) W (bivarShift (RingOps.ofField F) P b) ∧
    bivarToPoly (bivarShift (RingOps.ofField F) P b) =
      (bivarToPoly P).comp (C (C b) + C (X : F[X]) * (X : (F[X])[X])) := by
  let sh : (F[X])[X] := C (C b) + C (X : F[X]) * (X : (F[X])[X])
  have aux : ∀ (s : Nat) (hs : s ≤ L),
      let acc := bivarShiftIter (RingOps.ofField F) P b s
      (∀ (i : Fin K) (k : Fin L), acc i k ≠ 0 →
        i.val + (w - 1) * k.val + w * (L - s) ≤ W ∧ k.val + (L - s) < L) ∧
      bivarToPoly acc =
        ∑ r : Fin s, C (bivarColPoly P ⟨L - s + r.val, by have := r.isLt; omega⟩) * sh ^ r.val := by
    intro s; induction s with
    | zero =>
      intro _
      refine ⟨fun _ _ h => (h rfl).elim, ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact (bivarToPoly_eq_zero_iff _).mpr fun _ _ => rfl
    | succ s ih =>
      intro hs
      obtain ⟨hsp, hpoly⟩ := ih (by omega)
      set prev := bivarShiftIter (RingOps.ofField F) P b s
      set cur := bivarHornerStep (RingOps.ofField F) P (L - 1 - s) b prev
      have hcur_eq : bivarShiftIter (RingOps.ofField F) P b (s + 1) = cur := rfl
      rw [hcur_eq]
      have hL1 : L - 1 - s < L := by omega
      have hcur_entry (i : Fin K) (k : Fin L) :
          cur i k =
            (if k.val = 0 then P i ⟨L - 1 - s, by omega⟩ else 0) +
            (b * prev i k +
              if h1 : 1 ≤ i.val ∧ 1 ≤ k.val then prev ⟨i.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩ else 0) := by
        unfold cur bivarHornerStep RingOps.ofField
        dsimp only
        by_cases hk0 : k.val = 0
        · rw [dite_eq_left ⟨by omega, hk0⟩, ite_eq_left hk0]
        · rw [dite_eq_right (fun h => hk0 h.2), ite_eq_right hk0]
      constructor
      · intro i k hne
        rw [hcur_entry] at hne
        by_cases hbase : (if k.val = 0 then P i ⟨L - 1 - s, by omega⟩ else 0) ≠ 0
        · by_cases hk0 : k.val = 0
          · rw [ite_eq_left hk0] at hbase
            have := hsupp i ⟨L - 1 - s, by omega⟩ hbase
            dsimp only at this
            rw [hk0, Nat.mul_zero, Nat.add_zero]
            have hsub : L - (s + 1) = L - 1 - s := by omega
            rw [hsub]
            exact ⟨this, by omega⟩
          · rw [ite_eq_right hk0] at hbase; exact (hbase rfl).elim
        · push Not at hbase
          by_cases hlin : b * prev i k ≠ 0
          · have hp : prev i k ≠ 0 := right_ne_zero_of_mul hlin
            obtain ⟨h1, h2⟩ := hsp i k hp
            have hmw : w * (L - (s + 1)) ≤ w * (L - s) := Nat.mul_le_mul_left w (by omega)
            exact ⟨by omega, by omega⟩
          · push Not at hlin
            rw [hbase, hlin, zero_add, zero_add] at hne
            by_cases h1 : 1 ≤ i.val ∧ 1 ≤ k.val
            · rw [dite_eq_left h1] at hne
              obtain ⟨ha, hb⟩ := hsp ⟨i.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩ hne
              dsimp only at ha hb
              have hmul1 : (w - 1) * k.val = (w - 1) * (k.val - 1) + (w - 1) := by
                rw [← Nat.mul_add_one, show k.val - 1 + 1 = k.val by omega]
              have hmul2 : w * (L - s) = w * (L - (s + 1)) + w := by
                rw [← Nat.mul_add_one, show L - (s + 1) + 1 = L - s by omega]
              omega
            · rw [dite_eq_right h1] at hne; exact (hne rfl).elim
      · have hstep : bivarToPoly cur = C (bivarColPoly P ⟨L - 1 - s, hL1⟩) + sh * bivarToPoly prev := by
          ext k i
          rw [bivarToPoly_coeff_coeff, coeff_add, coeff_C, coeff_add]
          have hsh : ((sh * bivarToPoly prev).coeff k).coeff i =
              b * ((bivarToPoly prev).coeff k).coeff i +
                if hk1 : 1 ≤ k then if hi1 : 1 ≤ i then ((bivarToPoly prev).coeff (k - 1)).coeff (i - 1) else 0 else 0 := by
            dsimp only [sh]
            rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_add, coeff_C_mul]
            congr 1
            cases k with
            | zero => simp
            | succ k =>
              rw [coeff_X_mul, dite_eq_left (by omega)]
              cases i with
              | zero => simp
              | succ i => simp [coeff_X_mul]
          rw [hsh]
          have hbase_c : ((if k = 0 then bivarColPoly P ⟨L - 1 - s, by omega⟩ else 0 : F[X])).coeff i =
              if hi : i < K then if k = 0 then P ⟨i, hi⟩ ⟨L - 1 - s, by omega⟩ else 0 else 0 := by
            by_cases hk0 : k = 0
            · rw [ite_eq_left hk0]; unfold bivarColPoly; rw [vecToPoly_coeff]
              by_cases hi : i < K <;> simp [hi, hk0]
            · rw [ite_eq_right hk0, coeff_zero]
              by_cases hi : i < K <;> simp [hi, hk0]
          rw [hbase_c]
          by_cases hi : i < K
          · by_cases hk : k < L
            · rw [dite_eq_left hi, dite_eq_left hk, dite_eq_left hi, hcur_entry,
                bivarToPoly_coeff_coeff, dite_eq_left hi, dite_eq_left hk]
              congr 2
              by_cases hk1 : 1 ≤ k <;> by_cases hi1 : 1 ≤ i
              · rw [dite_eq_left ⟨hi1, hk1⟩, dite_eq_left hk1, dite_eq_left hi1,
                  bivarToPoly_coeff_coeff, dite_eq_left (show i - 1 < K by omega),
                  dite_eq_left (show k - 1 < L by omega)]
              · rw [dite_eq_right (fun h => hi1 h.1), dite_eq_left hk1, dite_eq_right hi1]
              · rw [dite_eq_right (fun h => hk1 h.2), dite_eq_right hk1]
              · rw [dite_eq_right (fun h => hi1 h.1), dite_eq_right hk1]
            · rw [dite_eq_left hi, dite_eq_right hk, dite_eq_left hi]
              rw [ite_eq_right (show k ≠ 0 by omega), zero_add,
                bivarToPoly_coeff_coeff, dite_eq_left hi, dite_eq_right hk, mul_zero, zero_add]
              by_cases hk1 : 1 ≤ k
              · rw [dite_eq_left hk1]
                by_cases hi1 : 1 ≤ i
                · rw [dite_eq_left hi1, bivarToPoly_coeff_coeff, dite_eq_left (by omega)]
                  by_cases hkm : k - 1 < L
                  · rw [dite_eq_left hkm]
                    symm; by_contra hne
                    have := (hsp ⟨i - 1, by omega⟩ ⟨k - 1, hkm⟩ hne).2
                    dsimp only at this; omega
                  · rw [dite_eq_right hkm]
                · rw [dite_eq_right hi1]
              · rw [dite_eq_right hk1]
          · rw [dite_eq_right hi, dite_eq_right hi, zero_add,
              bivarToPoly_coeff_coeff, dite_eq_right hi, mul_zero, zero_add]
            by_cases hk1 : 1 ≤ k
            · rw [dite_eq_left hk1]
              by_cases hi1 : 1 ≤ i
              · rw [dite_eq_left hi1, bivarToPoly_coeff_coeff]
                by_cases him : i - 1 < K
                · rw [dite_eq_left him]
                  by_cases hkm : k - 1 < L
                  · rw [dite_eq_left hkm]
                    symm; by_contra hne
                    have := (hsp ⟨i - 1, him⟩ ⟨k - 1, hkm⟩ hne).1
                    dsimp only at this
                    have hpos : w ≤ w * (L - s) := Nat.le_mul_of_pos_right w (by omega)
                    omega
                  · rw [dite_eq_right hkm]
                · rw [dite_eq_right him]
              · rw [dite_eq_right hi1]
            · rw [dite_eq_right hk1]
        rw [hstep, hpoly, Fin.sum_univ_succ, Finset.mul_sum]
        refine congrArg₂ (· + ·) ?_ ?_
        · change C (bivarColPoly P ⟨L - 1 - s, hL1⟩) = C (bivarColPoly P ⟨L - (s + 1) + 0, by omega⟩) * sh ^ 0
          rw [pow_zero, mul_one]
          congr 2; exact Fin.ext (by dsimp only; omega)
        · refine Finset.sum_congr rfl fun r _ => ?_
          have hidx : (⟨L - (s + 1) + r.succ.val, by have := r.succ.isLt; omega⟩ : Fin L) =
              ⟨L - s + r.val, by have := r.isLt; omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          change sh * (C (bivarColPoly P ⟨L - s + r.val, by have := r.isLt; omega⟩) * sh ^ r.val) =
            C (bivarColPoly P ⟨L - (s + 1) + r.succ.val, by have := r.succ.isLt; omega⟩) * sh ^ (r.val + 1)
          rw [hidx, pow_succ']; ring
  obtain ⟨h1, h2⟩ := aux L le_rfl
  refine ⟨fun i k hne => ?_, ?_⟩
  · have := (h1 i k hne).1; simp at this; exact this
  · unfold bivarShift; rw [h2]; unfold bivarToPoly
    rw [sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comp, C_comp, pow_comp, X_comp,
      show (⟨L - L + j.val, by have := j.isLt; omega⟩ : Fin L) = j from Fin.ext (by simp)]

theorem bivarShift_comp_ne_zero (g : (F[X])[X]) (hg : g ≠ 0) (b : F) :
    g.comp (C (C b) + C (X : F[X]) * (X : (F[X])[X])) ≠ 0 := by
  let sh : (F[X])[X] := C (C b) + C (X : F[X]) * (X : (F[X])[X])
  have hsh_deg : sh.natDegree = 1 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      have : k ≥ 2 := by omega
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ k => simp [sh]
    · apply le_natDegree_of_ne_zero (n := 1)
      simp [sh, X_ne_zero]
  intro hz
  have hd : g.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hz
    rw [natDegree_comp, hsh_deg, mul_one, natDegree_zero] at this
    exact this
  have hgC := eq_C_of_natDegree_eq_zero hd
  rw [hgC, C_comp] at hz
  rw [hgC, hz] at hg
  exact hg rfl

theorem bivarConstT_spec {K L : Nat} (P : Bivar F K L) (hK : 0 < K) :
    vecToPoly (bivarConstT (RingOps.ofField F) P) = (bivarToPoly P).map (evalRingHom 0) := by
  ext k
  rw [vecToPoly_coeff, coeff_map, bivarToPoly_coeff]
  by_cases hk : k < L
  · rw [dite_eq_left hk, dite_eq_left hk, coe_evalRingHom, ← coeff_zero_eq_eval_zero]
    unfold bivarColPoly bivarConstT
    rw [vecToPoly_coeff, dite_eq_left hK, dite_eq_left hK]
  · rw [dite_eq_right hk, dite_eq_right hk, map_zero]

/-- Core multiplicity invariant for recursive Sudan root extraction:
shifting by a root `b` of multiplicity `m` in `P(0, Y)` and stripping `T` yields
a nonzero polynomial whose `T = 0` specialization has degree at most `m`. -/
theorem sudan_multiplicity_step {K L w W : Nat} {P : Bivar F K L}
    (hsupp : WeightedSupported w W P) (hw : 1 ≤ w) (hWK : W < K) (hL : 0 < L)
    (hP0 : vecToPoly (bivarConstT (RingOps.ofField F) P) ≠ 0) (b : F) :
    let Q := bivarShift (RingOps.ofField F) P b
    let Q' := bivarStripT (RingOps.ofField F) Q
    let m := (vecToPoly (bivarConstT (RingOps.ofField F) P)).rootMultiplicity b
    bivarToPoly Q ≠ 0 ∧
    bivarMinT (RingOps.ofField F) Q ≤ m ∧
    (vecToPoly (bivarConstT (RingOps.ofField F) Q')).natDegree ≤ m := by
  have hK : 0 < K := by omega
  set P0 := vecToPoly (bivarConstT (RingOps.ofField F) P)
  set Q := bivarShift (RingOps.ofField F) P b
  set Q' := bivarStripT (RingOps.ofField F) Q
  set m := P0.rootMultiplicity b
  have hP_ne : bivarToPoly P ≠ 0 := by
    intro hz; apply hP0; change vecToPoly (bivarConstT (RingOps.ofField F) P) = 0
    rw [bivarConstT_spec P hK, hz, Polynomial.map_zero]
  obtain ⟨_, hQ_poly⟩ := bivarShift_spec hsupp hw hWK b
  have hQ_ne : bivarToPoly Q ≠ 0 := by
    rw [hQ_poly]; exact bivarShift_comp_ne_zero _ hP_ne b
  have hQ_coeff : ∀ k i, ((bivarToPoly Q).coeff k).coeff i =
      ∑ j : Fin L,
        if k ≤ j.val then ((bivarColPoly P j) * C ((j.val.choose k : F) * b ^ (j.val - k)) * X ^ k).coeff i
        else 0 := by
    intro k i
    rw [hQ_poly]; unfold bivarToPoly
    rw [sum_comp, finsetSum_coeff, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_lin_shift_pow]
    by_cases hkj : k ≤ j.val
    · rw [ite_eq_left hkj, ite_eq_left hkj, mul_assoc]
    · rw [ite_eq_right hkj, ite_eq_right hkj, mul_zero, coeff_zero]
  have hQ_lt : ∀ k i, i < k → ((bivarToPoly Q).coeff k).coeff i = 0 := by
    intro k i hik
    rw [hQ_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hkj : k ≤ j.val
    · rw [ite_eq_left hkj, coeff_mul_X_pow', ite_eq_right (by omega)]
    · exact ite_eq_right hkj
  have hQ_diag : ∀ k, ((bivarToPoly Q).coeff k).coeff k = (P0.comp (C b + X)).coeff k := by
    intro k
    rw [hQ_coeff]
    have hP0_sum : P0 = ∑ j : Fin L, C (P ⟨0, hK⟩ j) * X ^ j.val := by
      dsimp only [P0]; unfold vecToPoly bivarConstT
      refine Finset.sum_congr rfl fun j _ => ?_; rw [dite_eq_left hK]
    rw [hP0_sum, sum_comp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_C_add_X_pow]
    by_cases hkj : k ≤ j.val
    · rw [ite_eq_left hkj, ite_eq_left hkj, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, coeff_mul_C]
      unfold bivarColPoly; rw [vecToPoly_coeff, dite_eq_left hK]
    · rw [ite_eq_right hkj, ite_eq_right hkj, mul_zero]
  obtain ⟨g, hP0_fac, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P0 hP0 b
  have hg_ne : g.eval b ≠ 0 := fun h => hndvd (dvd_iff_isRoot.mpr h)
  have hdiag_m : ((bivarToPoly Q).coeff m).coeff m ≠ 0 := by
    rw [hQ_diag, hP0_fac, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_left,
      coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_comp,
      eval_add, eval_C, eval_X, add_zero]
    exact hg_ne
  have hm_le_deg : m ≤ P0.natDegree := natDegree_le_of_dvd (dvd_of_mul_right_eq g hP0_fac.symm) hP0 |> fun h => by
    simpa [natDegree_X_sub_C] using h
  have hdeg_lt_L : P0.natDegree < L := vecToPoly_natDegree_lt _ hL
  have hmL : m < L := by omega
  have hmK : m < K := by
    have hlc : P0.coeff P0.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    dsimp only [P0] at hlc
    rw [vecToPoly_coeff, dite_eq_left hdeg_lt_L] at hlc
    unfold bivarConstT at hlc; rw [dite_eq_left hK] at hlc
    have hs := hsupp ⟨0, hK⟩ ⟨P0.natDegree, hdeg_lt_L⟩ hlc
    dsimp only at hs
    have h1 : P0.natDegree ≤ w * P0.natDegree := Nat.le_mul_of_pos_left _ hw
    omega
  have hmin_le : bivarMinT (RingOps.ofField F) Q ≤ m := by
    by_contra hgt
    have hz := bivarMinT_before Q ⟨m, hmK⟩ (by dsimp only; omega) ⟨m, hmL⟩
    apply hdiag_m
    rw [bivarToPoly_coeff_coeff, dite_eq_left hmK, dite_eq_left hmL]
    exact hz
  refine ⟨hQ_ne, hmin_le, ?_⟩
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [vecToPoly_coeff]
  by_cases hkL : k < L
  · rw [dite_eq_left hkL]
    unfold bivarConstT; rw [dite_eq_left hK]
    change Q' ⟨0, hK⟩ ⟨k, hkL⟩ = 0
    unfold Q' bivarStripT
    dsimp only
    by_cases hlt : 0 + bivarMinT (RingOps.ofField F) Q < K
    · rw [dite_eq_left hlt]
      have hcc := bivarToPoly_coeff_coeff Q k (0 + bivarMinT (RingOps.ofField F) Q)
      rw [dite_eq_left hlt, dite_eq_left hkL] at hcc
      rw [← hcc]
      exact hQ_lt k _ (by omega)
    · exact dite_eq_right hlt
  · exact dite_eq_right hkL

end BivarShift

section SudanExtract

variable {F : Type} [Field F] [DecidableEq F]

private theorem sum_sq_le_sq_sum {ι : Type} (s : Finset ι) (f : ι → Nat) :
    ∑ x ∈ s, (f x) ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have : (f a + ∑ x ∈ s, f x) ^ 2 = (f a) ^ 2 + (∑ x ∈ s, f x) ^ 2 + 2 * f a * ∑ x ∈ s, f x := by ring
    omega

private theorem sum_rootMultiplicity_le_natDegree (f : F[X]) :
    ∑ b ∈ f.roots.toFinset, f.rootMultiplicity b ≤ f.natDegree := by
  have h1 : ∑ b ∈ f.roots.toFinset, f.rootMultiplicity b = f.roots.card := by
    calc ∑ b ∈ f.roots.toFinset, f.rootMultiplicity b
        = ∑ b ∈ f.roots.toFinset, f.roots.count b :=
          Finset.sum_congr rfl fun b _ => (count_roots f).symm
      _ = f.roots.card := Multiset.toFinset_sum_count_eq f.roots
  rw [h1]
  exact card_roots' f

private theorem sum_biUnion_le_nat {ι κ : Type} [DecidableEq κ] (s : Finset ι)
    (t : ι → Finset κ) (f : κ → Nat) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      omega
    omega

private theorem exactSudanNodes_inv {K L D W : Nat} {P : Bivar F K L}
    (hsupp : WeightedSupported D W P) (hWK : W < K) (hL : 0 < L) :
    ∀ d : Nat, d ≤ D →
      (∀ Q ∈ exactSudanNodes d P, WeightedSupported (D - d) W Q ∧
        (vecToPoly (bivarConstT (RingOps.ofField F) Q) ≠ 0 → bivarMinT (RingOps.ofField F) Q = 0)) ∧
      (∑ Q ∈ exactSudanNodes d P, (vecToPoly (bivarConstT (RingOps.ofField F) Q)).natDegree) ≤ L - 1 := by
  intro d; induction d with
  | zero =>
    intro _
    simp only [exactSudanNodes, Nat.sub_zero, Finset.mem_singleton, Finset.sum_singleton]
    have hst := bivarStripT_spec (w := D) (W := W) P
    refine ⟨fun Q hQ => ?_, ?_⟩
    · subst hQ
      refine ⟨hst.2.1 hsupp, fun hne => hst.2.2.2 fun hz => hne ?_⟩
      rw [bivarConstT_spec _ (by omega)]
      have hmul := hst.1; rw [hz] at hmul
      have hq0 : bivarToPoly (bivarStripT (RingOps.ofField F) P) = 0 := by
        rcases mul_eq_zero.mp hmul.symm with hc | hq
        · exact ((C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) hc).elim
        · exact hq
      rw [hq0, Polynomial.map_zero]
    · have := vecToPoly_natDegree_lt (bivarConstT (RingOps.ofField F) (bivarStripT (RingOps.ofField F) P)) hL
      omega
  | succ d ih =>
    intro hd
    obtain ⟨hmem, hsum⟩ := ih (by omega)
    constructor
    · intro Q' hQ'
      simp only [exactSudanNodes, Finset.mem_biUnion] at hQ'
      obtain ⟨Q, hQ, himg⟩ := hQ'
      by_cases hQ0 : vecToPoly (bivarConstT (RingOps.ofField F) Q) = 0
      · rw [ite_eq_left hQ0] at himg; simp at himg
      · rw [ite_eq_right hQ0, Finset.mem_image] at himg
        obtain ⟨b, _, rfl⟩ := himg
        have hsh := bivarShift_spec (hmem Q hQ).1 (by omega) hWK b
        have hst := bivarStripT_spec (w := D - (d + 1)) (W := W) (bivarShift (RingOps.ofField F) Q b)
        have hP_ne : bivarToPoly Q ≠ 0 := fun hz => hQ0 (by rw [bivarConstT_spec Q (by omega), hz, Polynomial.map_zero])
        have hQ_ne : bivarToPoly (bivarShift (RingOps.ofField F) Q b) ≠ 0 :=
          hsh.2 ▸ bivarShift_comp_ne_zero _ hP_ne b
        rw [show D - d - 1 = D - (d + 1) by omega] at hsh
        exact ⟨hst.2.1 hsh.1, fun _ => hst.2.2.2 hQ_ne⟩
    · simp only [exactSudanNodes]
      calc ∑ Q' ∈ (exactSudanNodes d P).biUnion _, (vecToPoly (bivarConstT (RingOps.ofField F) Q')).natDegree
          ≤ ∑ Q ∈ exactSudanNodes d P, ∑ Q' ∈ (if vecToPoly (bivarConstT (RingOps.ofField F) Q) = 0 then ∅
              else (vecToPoly (bivarConstT (RingOps.ofField F) Q)).roots.toFinset.image fun b =>
                bivarStripT (RingOps.ofField F) (bivarShift (RingOps.ofField F) Q b)),
              (vecToPoly (bivarConstT (RingOps.ofField F) Q')).natDegree := sum_biUnion_le_nat _ _ _
        _ ≤ ∑ Q ∈ exactSudanNodes d P, (vecToPoly (bivarConstT (RingOps.ofField F) Q)).natDegree := by
            refine Finset.sum_le_sum fun Q hQ => ?_
            by_cases hQ0 : vecToPoly (bivarConstT (RingOps.ofField F) Q) = 0
            · simp [hQ0]
            · rw [ite_eq_right hQ0]
              calc ∑ Q' ∈ (vecToPoly (bivarConstT (RingOps.ofField F) Q)).roots.toFinset.image
                      (fun b => bivarStripT (RingOps.ofField F) (bivarShift (RingOps.ofField F) Q b)),
                      (vecToPoly (bivarConstT (RingOps.ofField F) Q')).natDegree
                  ≤ ∑ b ∈ (vecToPoly (bivarConstT (RingOps.ofField F) Q)).roots.toFinset,
                      (vecToPoly (bivarConstT (RingOps.ofField F)
                        (bivarStripT (RingOps.ofField F) (bivarShift (RingOps.ofField F) Q b)))).natDegree :=
                    Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
                _ ≤ ∑ b ∈ (vecToPoly (bivarConstT (RingOps.ofField F) Q)).roots.toFinset,
                      (vecToPoly (bivarConstT (RingOps.ofField F) Q)).rootMultiplicity b :=
                    Finset.sum_le_sum fun b _ =>
                      (sudan_multiplicity_step (hmem Q hQ).1 (by omega) hWK hL hQ0 b).2.2
                _ ≤ (vecToPoly (bivarConstT (RingOps.ofField F) Q)).natDegree :=
                    sum_rootMultiplicity_le_natDegree _
        _ ≤ L - 1 := hsum

/-- Predicate asserting that Cantor–Zassenhaus coins `rs` separate all distinct roots
of every `T = 0` specialization across the deterministic Sudan tree of `P`. -/
def SudanTreeSep {K L t : Nat} (D h : Nat) (P : Bivar F K L) (rs : Fin t → F) : Prop :=
  ∀ d : Nat, d ≤ D → ∀ Q ∈ exactSudanNodes d P,
    SeparatesAll h rs (vecToPoly (bivarConstT (RingOps.ofField F) Q)).roots.toFinset

/-- Fraction of CZ coins failing `SudanTreeSep` is at most `(D + 1) * (L - 1)^2 / 2^t`. -/
theorem sudanTreeSep_fail_count [Fintype F] [CharP F 2] {K L D W t h : Nat}
    (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    {P : Bivar F K L} (hsupp : WeightedSupported D W P) (hWK : W < K) (hL : 0 < L) :
    2 ^ t * eventCount (Fin t → F) (fun rs => ¬ SudanTreeSep D h P rs) ≤
      (D + 1) * (L - 1) ^ 2 * Fintype.card (Fin t → F) := by
  classical
  have hsub : eventCount (Fin t → F) (fun rs => ¬ SudanTreeSep D h P rs) ≤
      ∑ d ∈ Finset.range (D + 1), ∑ Q ∈ exactSudanNodes d P,
        eventCount (Fin t → F) (fun rs =>
          ¬ SeparatesAll h rs (vecToPoly (bivarConstT (RingOps.ofField F) Q)).roots.toFinset) := by
    have hf : (Finset.univ.filter fun rs : Fin t → F => ¬ SudanTreeSep D h P rs) ⊆
        (Finset.range (D + 1)).biUnion fun d =>
          (exactSudanNodes d P).biUnion fun Q =>
            Finset.univ.filter fun rs =>
              ¬ SeparatesAll h rs (vecToPoly (bivarConstT (RingOps.ofField F) Q)).roots.toFinset := by
      intro rs hrs
      have hns : ¬ SudanTreeSep D h P rs := (Finset.mem_filter.mp hrs).2
      unfold SudanTreeSep at hns; push Not at hns
      obtain ⟨d, hd, Q, hQ, hbad⟩ := hns
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨Q, hQ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩⟩
    rw [show eventCount (Fin t → F) (fun rs => ¬ SudanTreeSep D h P rs) =
        (Finset.univ.filter fun rs : Fin t → F => ¬ SudanTreeSep D h P rs).card by
      unfold eventCount; congr 1; ext rs; simp]
    refine (Finset.card_le_card hf).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => ?_))
    refine Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun Q _ => ?_))
    unfold eventCount; congr 1; ext rs; simp
  calc 2 ^ t * eventCount (Fin t → F) (fun rs => ¬ SudanTreeSep D h P rs)
      ≤ ∑ d ∈ Finset.range (D + 1), ∑ Q ∈ exactSudanNodes d P,
          2 ^ t * eventCount (Fin t → F) (fun rs =>
            ¬ SeparatesAll h rs (vecToPoly (bivarConstT (RingOps.ofField F) Q)).roots.toFinset) := by
        refine (Nat.mul_le_mul_left _ hsub).trans ?_
        rw [Finset.mul_sum]; exact le_of_eq (Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _)
    _ ≤ ∑ d ∈ Finset.range (D + 1), ∑ Q ∈ exactSudanNodes d P,
          (vecToPoly (bivarConstT (RingOps.ofField F) Q)).roots.toFinset.card ^ 2 * Fintype.card (Fin t → F) := by
        refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun Q _ =>
          separatesAll_fail_count hh hcard _
    _ ≤ ∑ d ∈ Finset.range (D + 1), (L - 1) ^ 2 * Fintype.card (Fin t → F) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [← Finset.sum_mul]
        refine Nat.mul_le_mul_right _ ?_
        have hsq : ∑ Q ∈ exactSudanNodes d P,
            (vecToPoly (bivarConstT (RingOps.ofField F) Q)).roots.toFinset.card ^ 2 ≤
            ∑ Q ∈ exactSudanNodes d P,
              (vecToPoly (bivarConstT (RingOps.ofField F) Q)).natDegree ^ 2 :=
          Finset.sum_le_sum fun Q _ => Nat.pow_le_pow_left
            ((Multiset.toFinset_card_le _).trans (card_roots' _)) 2
        exact hsq.trans ((sum_sq_le_sq_sum _ _).trans
          (Nat.pow_le_pow_left (exactSudanNodes_inv hsupp hWK hL d (by
            have := Finset.mem_range.mp hd; omega)).2 2))
    _ = (D + 1) * (L - 1) ^ 2 * Fintype.card (Fin t → F) := by simp [mul_assoc]

/-- Total number of `some` entries and sum of a weight over a `Fin n → Option β` array. -/
private theorem list_sum_filterMap_ofFn {β : Type} {n : Nat} (w : β → Nat)
    (xs : Fin n → Option β) :
    (((List.ofFn xs).filterMap id).map w).sum =
      ∑ i : Fin n, match xs i with | none => 0 | some x => w x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filterMap_cons, Fin.sum_univ_succ]
    have hih := ih (fun i => xs i.succ)
    cases h0 : xs 0 with
    | none => simp only [id_eq, zero_add]; exact hih
    | some x =>
      simp only [id_eq, List.map_cons, List.sum_cons]
      exact congrArg (w x + ·) hih

private theorem filterMap_length_eq_sum {β : Type} {n : Nat} (xs : Fin n → Option β) :
    ((List.ofFn xs).filterMap id).length =
      ∑ i : Fin n, match xs i with | none => 0 | some _ => 1 := by
  simpa using list_sum_filterMap_ofFn (fun _ => 1) xs

private theorem mem_compactOpt_iff_of_fit {β : Type} {n k : Nat} {xs : Fin n → Option β}
    (hfit : ((List.ofFn xs).filterMap id).length ≤ k) (x : β) :
    (∃ i : Fin k, compactOpt k xs i = some x) ↔ (∃ j : Fin n, xs j = some x) := by
  have heq := compactOpt_toList_eq xs hfit
  have h1 : (∃ i : Fin k, compactOpt k xs i = some x) ↔ x ∈ (List.ofFn (compactOpt k xs)).filterMap id := by
    simp only [List.mem_filterMap, List.mem_ofFn, id_eq]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨some x, ⟨i, hi⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi⟩, rfl⟩; exact ⟨i, hi⟩
  have h2 : (∃ j : Fin n, xs j = some x) ↔ x ∈ (List.ofFn xs).filterMap id := by
    simp only [List.mem_filterMap, List.mem_ofFn, id_eq]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨some x, ⟨j, hj⟩, rfl⟩
    · rintro ⟨_, ⟨j, hj⟩, rfl⟩; exact ⟨j, hj⟩
  rw [h1, h2, heq]

/-- Tail polynomial `∑_{k < D + 1 - d} p(d + k) * X^k`. -/
private noncomputable def polyTail {D : Nat} (p : Fin (D + 1) → F) (d : Nat) : F[X] :=
  ∑ r ∈ Finset.range (D + 1 - d),
    if hr : d + r < D + 1 then C (p ⟨d + r, hr⟩) * X ^ r else 0

omit [DecidableEq F] in
private theorem polyTail_zero {D : Nat} (p : Fin (D + 1) → F) :
    polyTail p 0 = vecToPoly p := by
  unfold polyTail vecToPoly
  rw [Nat.sub_zero, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left (by simp [i.isLt])]; simp

omit [DecidableEq F] in
private theorem polyTail_last {D : Nat} (p : Fin (D + 1) → F) :
    polyTail p D = C (p ⟨D, Nat.lt_succ_self D⟩) := by
  unfold polyTail
  rw [show D + 1 - D = 1 by omega, Finset.sum_range_one]
  simp

omit [DecidableEq F] in
private theorem polyTail_step {D : Nat} (p : Fin (D + 1) → F) (d : Nat) (hd : d < D) :
    polyTail p d = C (p ⟨d, by omega⟩) + X * polyTail p (d + 1) := by
  unfold polyTail
  rw [show D + 1 - d = (D + 1 - (d + 1)) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
  rw [add_comm]
  congr 1
  · simp [show d < D + 1 by omega]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrr := Finset.mem_range.mp hr
    rw [dite_eq_left (show d + (r + 1) < D + 1 by omega),
      dite_eq_left (show d + 1 + r < D + 1 by omega),
      show (⟨d + (r + 1), _⟩ : Fin (D + 1)) = ⟨d + 1 + r, by omega⟩ from Fin.ext (by dsimp only; omega),
      pow_succ']
    ring

private def SudanNodeInv {D K L cap : Nat} (W : Nat) (P : Bivar F K L) (d : Nat)
    (nodes : Fin cap → Option (SudanNode F D K L)) : Prop :=
  (∀ i nd, nodes i = some nd →
    nd.2 ∈ exactSudanNodes d P ∧
    WeightedSupported (D - d) W nd.2 ∧
    bivarMinT (RingOps.ofField F) nd.2 < K ∧
    vecToPoly (bivarConstT (RingOps.ofField F) nd.2) ≠ 0 ∧
    1 ≤ (vecToPoly (bivarConstT (RingOps.ofField F) nd.2)).natDegree) ∧
  (∀ i j n1 n2, nodes i = some n1 → nodes j = some n2 →
    (∀ r : Fin (D + 1), r.val < d → n1.1 r = n2.1 r) → i = j) ∧
  (∑ i : Fin cap, match nodes i with
    | none => 0
    | some nd => (vecToPoly (bivarConstT (RingOps.ofField F) nd.2)).natDegree) ≤ L - 1

/-- Completeness and overflow-free guarantee of `sudanExtract` over `𝔽_{2^h}`. -/
theorem sudanExtract_spec [Fintype F] [CharP F 2] {D K L cap t h W : Nat}
    (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    (hWK : W < K) (hL : 0 < L) (hcap : L - 1 ≤ cap)
    {P : Bivar F K L} (hsupp : WeightedSupported D W P)
    (hP : bivarToPoly P ≠ 0) (rs : Fin t → F) (hsep : SudanTreeSep D h P rs)
    (p : Fin (D + 1) → F) (hroot : (bivarToPoly P).eval (vecToPoly p) = 0) :
    ∃ i : Fin cap, sudanExtract (RingOps.ofField F) (cap := cap) h rs P i = some p := by
  have hK : 0 < K := by omega
  set P0 := bivarStripT (RingOps.ofField F) P
  have hst0 := bivarStripT_spec (w := D) (W := W) P
  have hP0_ne : bivarToPoly P0 ≠ 0 := fun hz => hP (by rw [hst0.1, hz, mul_zero])
  have hP0_min : bivarMinT (RingOps.ofField F) P0 < K := (bivarMinT_lt_iff P0).mpr hP0_ne
  have hP0_const_ne : vecToPoly (bivarConstT (RingOps.ofField F) P0) ≠ 0 := hst0.2.2.1 hP
  have hP0_root : (bivarToPoly P0).eval (vecToPoly p) = 0 := by
    rw [hst0.1, eval_mul, eval_C] at hroot
    exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero _ X_ne_zero)
  have hP0_r0 : (vecToPoly (bivarConstT (RingOps.ofField F) P0)).eval ((vecToPoly p).eval 0) = 0 := by
    rw [bivarConstT_spec P0 hK, ← bivarToPoly_eval_eval, hP0_root, eval_zero]
  have hP0_deg1 : 1 ≤ (vecToPoly (bivarConstT (RingOps.ofField F) P0)).natDegree := by
    have h1 : 1 ≤ (vecToPoly (bivarConstT (RingOps.ofField F) P0)).roots.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨_, (mem_roots hP0_const_ne).mpr hP0_r0⟩
    exact h1.trans (card_roots' _)
  have hP0_degL : (vecToPoly (bivarConstT (RingOps.ofField F) P0)).natDegree ≤ L - 1 := by
    have := vecToPoly_natDegree_lt (bivarConstT (RingOps.ofField F) P0) hL; omega
  have hcap_pos : 0 < cap := by omega
  let init : Fin cap → Option (SudanNode F D K L) := fun i =>
    if i.val = 0 ∧ bivarMinT (RingOps.ofField F) P0 < K ∧ 2 ≤ polyLen (RingOps.ofField F) (bivarConstT (RingOps.ofField F) P0) then
      some (fun _ => 0, P0)
    else none
  have hinv_iter : ∀ d : Nat, d ≤ D →
      SudanNodeInv W P d (sudanIter (RingOps.ofField F) h rs init d) ∧
      ∃ i : Fin cap, ∃ nd, sudanIter (RingOps.ofField F) h rs init d i = some nd ∧
        (∀ r : Fin (D + 1), r.val < d → nd.1 r = p r) ∧
        (bivarToPoly nd.2).eval (polyTail p d) = 0 := by
    intro d; induction d with
    | zero =>
      intro _
      have hpl : 2 ≤ polyLen (RingOps.ofField F) (bivarConstT (RingOps.ofField F) P0) := by
        rw [polyLen_eq_succ_natDegree _ hP0_const_ne]; omega
      have hinit_eq : ∀ i : Fin cap, init i = if i.val = 0 then some (fun _ => 0, P0) else none := fun i => by
        dsimp only [init]; by_cases hi : i.val = 0 <;> simp [hi, hP0_min, hpl]
      refine ⟨⟨fun i nd hi => ?_, fun i j _ _ hi hj _ => ?_, ?_⟩, ⟨0, hcap_pos⟩, (fun _ => 0, P0), ?_, fun _ hr => by omega, ?_⟩
      · change init i = some nd at hi
        rw [hinit_eq] at hi
        by_cases h0 : i.val = 0
        · rw [ite_eq_left h0, Option.some.injEq] at hi; subst hi
          exact ⟨Finset.mem_singleton_self _, by simpa using hst0.2.1 hsupp, hP0_min, hP0_const_ne, hP0_deg1⟩
        · rw [ite_eq_right h0] at hi; cases hi
      · change init i = some _ at hi; change init j = some _ at hj
        rw [hinit_eq] at hi hj
        have hi0 : i.val = 0 := by by_contra h; rw [ite_eq_right h] at hi; cases hi
        have hj0 : j.val = 0 := by by_contra h; rw [ite_eq_right h] at hj; cases hj
        exact Fin.ext (hi0.trans hj0.symm)
      · show (∑ i : Fin cap, match init i with | none => 0 | some nd => (vecToPoly (bivarConstT (RingOps.ofField F) nd.2)).natDegree) ≤ L - 1
        rw [Finset.sum_eq_single ⟨0, hcap_pos⟩]
        · rw [hinit_eq, ite_eq_left rfl]; exact hP0_degL
        · intro i _ hne; rw [hinit_eq, ite_eq_right (fun h => hne (Fin.ext h))]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · exact (hinit_eq ⟨0, hcap_pos⟩).trans (ite_eq_left rfl)
      · rw [polyTail_zero]; exact hP0_root
    | succ d ih =>
      intro hd
      obtain ⟨⟨hmem, hpref, hsum⟩, ip, ndp, hndp, hndp_pref, hndp_root⟩ := ih (by omega)
      set nodes := sudanIter (RingOps.ofField F) h rs init d
      set children : Fin (cap * L) → Option (SudanNode F D K L) := fun idx =>
        let u : Fin cap := ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
        let v : Fin L := ⟨idx.val % L, Nat.mod_lt _ hL⟩
        match nodes u with
        | none => none
        | some node =>
          let roots := czRoots (RingOps.ofField F) h rs (bivarConstT (RingOps.ofField F) node.2)
          match roots v with
          | none => none
          | some b =>
            let P' := bivarStripT (RingOps.ofField F) (bivarShift (RingOps.ofField F) node.2 b)
            if bivarMinT (RingOps.ofField F) P' < K ∧ 2 ≤ polyLen (RingOps.ofField F) (bivarConstT (RingOps.ofField F) P') then
              some (setCoeff node.1 d b, P')
            else none
      have hstep_eq : sudanIter (RingOps.ofField F) h rs init (d + 1) = compactOpt cap children := rfl
      rw [hstep_eq]
      let pairEq : (Fin cap × Fin L) ≃ Fin (cap * L) :=
        { toFun := fun p => ⟨p.1.val * L + p.2.val, by
            have := p.1.isLt; have := p.2.isLt
            calc p.1.val * L + p.2.val < p.1.val * L + L := by omega
              _ = (p.1.val + 1) * L := by ring
              _ ≤ cap * L := Nat.mul_le_mul_right L (by omega)⟩
          invFun := fun idx => (⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩,
            ⟨idx.val % L, Nat.mod_lt _ hL⟩)
          left_inv := fun ⟨u, v⟩ => Prod.ext
            (Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt v.isLt, Nat.add_zero]))
            (Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]))
          right_inv := fun idx => Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]) }
      let childAt (u : Fin cap) (v : Fin L) : Option (SudanNode F D K L) :=
        children (pairEq (u, v))
      have hchildAt_eq (u : Fin cap) (v : Fin L) :
          childAt u v = match nodes u with
          | none => none
          | some node =>
            match czRoots (RingOps.ofField F) h rs (bivarConstT (RingOps.ofField F) node.2) v with
            | none => none
            | some b =>
              let P' := bivarStripT (RingOps.ofField F) (bivarShift (RingOps.ofField F) node.2 b)
              if bivarMinT (RingOps.ofField F) P' < K ∧ 2 ≤ polyLen (RingOps.ofField F) (bivarConstT (RingOps.ofField F) P') then
                some (setCoeff node.1 d b, P')
              else none := by
        dsimp only [childAt, children]
        have hfu : (⟨(pairEq (u, v)).val / L, (Nat.div_lt_iff_lt_mul hL).mpr (pairEq (u, v)).isLt⟩ : Fin cap) = u :=
          Fin.ext (by change (u.val * L + v.val) / L = u.val; rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt v.isLt, Nat.add_zero])
        have hfv : (⟨(pairEq (u, v)).val % L, Nat.mod_lt _ hL⟩ : Fin L) = v :=
          Fin.ext (by change (u.val * L + v.val) % L = v.val; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt])
        rw [hfu, hfv]
      have hchild_prop : ∀ u v nd', childAt u v = some nd' →
          ∃ node b, nodes u = some node ∧
            czRoots (RingOps.ofField F) h rs (bivarConstT (RingOps.ofField F) node.2) v = some b ∧
            b ∈ (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).roots.toFinset ∧
            nd' = (setCoeff node.1 d b, bivarStripT (RingOps.ofField F) (bivarShift (RingOps.ofField F) node.2 b)) ∧
            nd'.2 ∈ exactSudanNodes (d + 1) P ∧
            WeightedSupported (D - (d + 1)) W nd'.2 ∧
            bivarMinT (RingOps.ofField F) nd'.2 < K ∧
            vecToPoly (bivarConstT (RingOps.ofField F) nd'.2) ≠ 0 ∧
            1 ≤ (vecToPoly (bivarConstT (RingOps.ofField F) nd'.2)).natDegree ∧
            (vecToPoly (bivarConstT (RingOps.ofField F) nd'.2)).natDegree ≤
              (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).rootMultiplicity b := by
        intro u v nd' hc
        rw [hchildAt_eq] at hc
        cases hnu : nodes u with
        | none => rw [hnu] at hc; cases hc
        | some node =>
          rw [hnu] at hc; dsimp only at hc
          cases hrv : czRoots (RingOps.ofField F) h rs (bivarConstT (RingOps.ofField F) node.2) v with
          | none => rw [hrv] at hc; cases hc
          | some b =>
            rw [hrv] at hc; dsimp only at hc
            set P' := bivarStripT (RingOps.ofField F) (bivarShift (RingOps.ofField F) node.2 b)
            by_cases hkeep : bivarMinT (RingOps.ofField F) P' < K ∧ 2 ≤ polyLen (RingOps.ofField F) (bivarConstT (RingOps.ofField F) P')
            · rw [ite_eq_left hkeep, Option.some.injEq] at hc
              obtain ⟨hn_ex, hn_sup, _, hn_cne, _⟩ := hmem u node hnu
              have hcz := czRoots_spec hh hcard rs (bivarConstT (RingOps.ofField F) node.2) hn_cne
              have hb : b ∈ (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).roots.toFinset := hcz.1 v b hrv
              have hsh := bivarShift_spec hn_sup (by omega) hWK b
              have hst := bivarStripT_spec (w := D - d - 1) (W := W) (bivarShift (RingOps.ofField F) node.2 b)
              have hms := sudan_multiplicity_step hn_sup (by omega) hWK hL hn_cne b
              have hP'_cne : vecToPoly (bivarConstT (RingOps.ofField F) P') ≠ 0 := hst.2.2.1 hms.1
              have hP'_deg1 : 1 ≤ (vecToPoly (bivarConstT (RingOps.ofField F) P')).natDegree := by
                have := polyLen_eq_succ_natDegree _ hP'_cne; have := hkeep.2; omega
              have hP'_ex : P' ∈ exactSudanNodes (d + 1) P := by
                simp only [exactSudanNodes, Finset.mem_biUnion]
                exact ⟨node.2, hn_ex, by rw [ite_eq_right hn_cne, Finset.mem_image]; exact ⟨b, hb, rfl⟩⟩
              exact ⟨node, b, rfl, hrv, hb, hc.symm, hc ▸ hP'_ex, by
                rw [← hc]; simpa [show D - d - 1 = D - (d + 1) by omega] using hst.2.1 hsh.1,
                hc ▸ hkeep.1, hc ▸ hP'_cne, hc ▸ hP'_deg1, hc ▸ hms.2.2⟩
            · rw [ite_eq_right hkeep] at hc; cases hc
      let wt (nd : SudanNode F D K L) : Nat := (vecToPoly (bivarConstT (RingOps.ofField F) nd.2)).natDegree
      have hchild_sum_le : ∑ idx : Fin (cap * L), (match children idx with | none => 0 | some nd' => wt nd') ≤ L - 1 := by
        rw [← Equiv.sum_comp pairEq, Fintype.sum_prod_type]
        refine (Finset.sum_le_sum fun u _ => ?_).trans hsum
        cases hnu : nodes u with
        | none =>
          simp only [childAt, hchildAt_eq, hnu, Finset.sum_const_zero, le_refl]
        | some node =>
          have hn_cne := (hmem u node hnu).2.2.2.1
          have hcz := czRoots_spec hh hcard rs (bivarConstT (RingOps.ofField F) node.2) hn_cne
          set S := (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).roots.toFinset
          set rts := czRoots (RingOps.ofField F) h rs (bivarConstT (RingOps.ofField F) node.2)
          have h1 : ∑ v : Fin L, (match children (pairEq (u, v)) with | none => 0 | some nd' => wt nd') ≤
              ∑ v : Fin L, match rts v with | none => 0 | some b => (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).rootMultiplicity b := by
            refine Finset.sum_le_sum fun v _ => ?_
            cases hc : childAt u v with
            | none => change (match childAt u v with | none => 0 | some nd' => wt nd') ≤ _; rw [hc]; exact Nat.zero_le _
            | some nd' =>
              obtain ⟨node', b, hnu', hrv, _, _, _, _, _, _, _, hle⟩ := hchild_prop u v nd' hc
              have heq : node' = node := Option.some.inj (hnu'.symm.trans hnu)
              subst heq
              change (match childAt u v with | none => 0 | some nd' => wt nd') ≤ _
              rw [hc, show rts v = some b from hrv]
              exact hle
          have h2 : ∑ v : Fin L, (match rts v with | none => 0 | some b => (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).rootMultiplicity b) ≤
              ∑ b ∈ S, (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).rootMultiplicity b := by
            let V := Finset.univ.filter fun v : Fin L => (rts v).isSome
            rw [← Finset.sum_subset (Finset.subset_univ V) fun v _ hv => by
              simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hv
              cases hrt : rts v with
              | none => rfl
              | some _ => rw [hrt] at hv; simp at hv]
            let g : Fin L → F := fun v => (rts v).getD 0
            have hg_sub : V.image g ⊆ S := by
              intro b hb; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
              obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv).2
              simpa [g, hx] using hcz.1 v x hx
            have hg_inj : Set.InjOn g V := by
              intro v1 hv1 v2 hv2 he
              obtain ⟨x1, hx1⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv1).2
              obtain ⟨x2, hx2⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv2).2
              simp only [g, hx1, hx2, Option.getD_some] at he; subst he
              exact hcz.2.1 v1 v2 x1 hx1 hx2
            calc ∑ v ∈ V, (match rts v with | none => 0 | some b => (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).rootMultiplicity b)
                = ∑ v ∈ V, (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).rootMultiplicity (g v) := by
                  refine Finset.sum_congr rfl fun v hv => ?_
                  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv).2
                  simp [g, hx]
              _ = ∑ b ∈ V.image g, (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).rootMultiplicity b :=
                  (Finset.sum_image (f := fun b => (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).rootMultiplicity b) hg_inj).symm
              _ ≤ ∑ b ∈ S, (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).rootMultiplicity b :=
                  Finset.sum_le_sum_of_subset hg_sub
          exact h1.trans (h2.trans (sum_rootMultiplicity_le_natDegree _))
      have hfit : ((List.ofFn children).filterMap id).length ≤ cap := by
        rw [filterMap_length_eq_sum]
        refine (Finset.sum_le_sum fun idx _ => ?_).trans (hchild_sum_le.trans hcap)
        cases hc : children idx with
        | none => exact le_rfl
        | some nd' =>
          have hc' : childAt (pairEq.symm idx).1 (pairEq.symm idx).2 = some nd' := by
            change children (pairEq (pairEq.symm idx)) = some nd'; rwa [pairEq.apply_symm_apply]
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hdeg1, _⟩ := hchild_prop _ _ nd' hc'
          exact hdeg1
      have hchild_nd : ((List.ofFn children).filterMap id).Nodup := by
        refine nodup_filterMap_of_inj fun idx1 idx2 nd' h1 h2 => ?_
        have hc1 : childAt (pairEq.symm idx1).1 (pairEq.symm idx1).2 = some nd' := by
          change children (pairEq (pairEq.symm idx1)) = some nd'; rwa [pairEq.apply_symm_apply]
        have hc2 : childAt (pairEq.symm idx2).1 (pairEq.symm idx2).2 = some nd' := by
          change children (pairEq (pairEq.symm idx2)) = some nd'; rwa [pairEq.apply_symm_apply]
        set p1 := pairEq.symm idx1
        set p2 := pairEq.symm idx2
        obtain ⟨n1, b1, hn1, hr1, _, he1, _⟩ := hchild_prop p1.1 p1.2 nd' hc1
        obtain ⟨n2, b2, hn2, hr2, _, he2, _⟩ := hchild_prop p2.1 p2.2 nd' hc2
        have hpeq := congrArg Prod.fst (he1.symm.trans he2)
        have hu : p1.1 = p2.1 := hpref p1.1 p2.1 n1 n2 hn1 hn2 fun r hr => by
          have := congrFun hpeq r
          simpa [setCoeff, show r.val ≠ d by omega] using this
        have hneq : n1 = n2 := Option.some.inj (hn1.symm.trans (hu ▸ hn2))
        subst hneq
        have hb : b1 = b2 := by
          have := congrFun hpeq ⟨d, by omega⟩
          simpa [setCoeff] using this
        subst hb
        have hv : p1.2 = p2.2 := (czRoots_spec hh hcard rs _ (hmem p1.1 n1 hn1).2.2.2.1).2.1 p1.2 p2.2 b1 hr1 hr2
        exact pairEq.symm.injective (Prod.ext hu hv)
      refine ⟨⟨fun i nd' hi => ?_, fun i j n1 n2 hi hj hpeq => ?_, ?_⟩, ?_⟩
      · obtain ⟨idx, hidx⟩ := compactOpt_mem_of_some hi
        have hc : childAt (pairEq.symm idx).1 (pairEq.symm idx).2 = some nd' := by
          change children (pairEq (pairEq.symm idx)) = some nd'; rwa [pairEq.apply_symm_apply]
        obtain ⟨_, _, _, _, _, _, a1, a2, a3, a4, a5, _⟩ := hchild_prop _ _ nd' hc
        exact ⟨a1, a2, a3, a4, a5⟩
      · obtain ⟨idx1, hidx1⟩ := compactOpt_mem_of_some hi
        obtain ⟨idx2, hidx2⟩ := compactOpt_mem_of_some hj
        have hc1 : childAt (pairEq.symm idx1).1 (pairEq.symm idx1).2 = some n1 := by
          change children (pairEq (pairEq.symm idx1)) = some n1; rwa [pairEq.apply_symm_apply]
        have hc2 : childAt (pairEq.symm idx2).1 (pairEq.symm idx2).2 = some n2 := by
          change children (pairEq (pairEq.symm idx2)) = some n2; rwa [pairEq.apply_symm_apply]
        obtain ⟨m1, b1, hm1, _, _, he1, _⟩ := hchild_prop _ _ n1 hc1
        obtain ⟨m2, b2, hm2, _, _, he2, _⟩ := hchild_prop _ _ n2 hc2
        have hu : (pairEq.symm idx1).1 = (pairEq.symm idx2).1 := hpref _ _ m1 m2 hm1 hm2 fun r hr => by
          have := hpeq r (by omega)
          rw [he1, he2] at this; simpa [setCoeff, show r.val ≠ d by omega] using this
        have hmeq : m1 = m2 := Option.some.inj (hm1.symm.trans (hu ▸ hm2))
        subst hmeq
        have hb : b1 = b2 := by
          have := hpeq ⟨d, by omega⟩ (by dsimp only; omega)
          rw [he1, he2] at this; simpa [setCoeff] using this
        subst hb
        have hneq : n1 = n2 := he1.trans he2.symm
        subst hneq
        have hi_lt : i.val < ((List.ofFn children).filterMap id).length := by
          unfold compactOpt at hi; by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
        have hj_lt : j.val < ((List.ofFn children).filterMap id).length := by
          unfold compactOpt at hj; by_contra hge; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
        unfold compactOpt at hi hj
        rw [List.getElem?_eq_getElem hi_lt, Option.some.injEq] at hi
        rw [List.getElem?_eq_getElem hj_lt, Option.some.injEq] at hj
        exact Fin.ext ((List.Nodup.getElem_inj_iff hchild_nd).mp (hi.trans hj.symm))
      · have h1 := list_sum_filterMap_ofFn wt (compactOpt cap children)
        have h2 := list_sum_filterMap_ofFn wt children
        rw [compactOpt_toList_eq children hfit] at h1
        exact (Finset.sum_congr rfl fun i _ => by cases compactOpt cap children i <;> rfl).trans_le
          ((h1.symm.trans h2).trans_le
            ((Finset.sum_congr rfl fun i _ => by cases children i <;> rfl).trans_le hchild_sum_le))
      · set bd := p ⟨d, by omega⟩
        obtain ⟨hp_ex, hp_sup, _, hp_cne, _⟩ := hmem ip ndp hndp
        have htail_ev : (polyTail p d).eval 0 = bd := by
          rw [polyTail_step p d (by omega), eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero]
        have hbd_root : bd ∈ (vecToPoly (bivarConstT (RingOps.ofField F) ndp.2)).roots.toFinset := by
          rw [Multiset.mem_toFinset, mem_roots hp_cne, IsRoot.def, bivarConstT_spec _ hK,
            ← htail_ev, ← bivarToPoly_eval_eval, hndp_root, eval_zero]
        have hcz := czRoots_spec hh hcard rs (bivarConstT (RingOps.ofField F) ndp.2) hp_cne
        obtain ⟨vp, hvp⟩ := hcz.2.2 (hsep d (by omega) ndp.2 hp_ex) bd hbd_root
        set P' := bivarStripT (RingOps.ofField F) (bivarShift (RingOps.ofField F) ndp.2 bd)
        have hsh := bivarShift_spec hp_sup (by omega) hWK bd
        have hst := bivarStripT_spec (w := D - d - 1) (W := W) (bivarShift (RingOps.ofField F) ndp.2 bd)
        have hms := sudan_multiplicity_step hp_sup (by omega) hWK hL hp_cne bd
        have hP'_ne : bivarToPoly P' ≠ 0 := fun hz => hms.1 (by rw [hst.1, hz, mul_zero])
        have hP'_min : bivarMinT (RingOps.ofField F) P' < K := (bivarMinT_lt_iff P').mpr hP'_ne
        have hP'_root : (bivarToPoly P').eval (polyTail p (d + 1)) = 0 := by
          have hq_r : (bivarToPoly (bivarShift (RingOps.ofField F) ndp.2 bd)).eval (polyTail p (d + 1)) = 0 := by
            rw [hsh.2, eval_comp, eval_add, eval_C, eval_mul, eval_C, eval_X,
              ← polyTail_step p d (by omega)]
            exact hndp_root
          rw [hst.1, eval_mul, eval_C] at hq_r
          exact (mul_eq_zero.mp hq_r).resolve_left (pow_ne_zero _ X_ne_zero)
        have hP'_cne := hst.2.2.1 hms.1
        have hP'_deg1 : 1 ≤ (vecToPoly (bivarConstT (RingOps.ofField F) P')).natDegree := by
          have hr : (vecToPoly (bivarConstT (RingOps.ofField F) P')).eval ((polyTail p (d + 1)).eval 0) = 0 := by
            rw [bivarConstT_spec P' hK, ← bivarToPoly_eval_eval, hP'_root, eval_zero]
          have hc1 : 1 ≤ (vecToPoly (bivarConstT (RingOps.ofField F) P')).roots.card :=
            Multiset.card_pos_iff_exists_mem.mpr ⟨_, (mem_roots hP'_cne).mpr hr⟩
          exact hc1.trans (card_roots' (vecToPoly (bivarConstT (RingOps.ofField F) P')))
        have hP'_pl : 2 ≤ polyLen (RingOps.ofField F) (bivarConstT (RingOps.ofField F) P') := by
          have hpl := polyLen_eq_succ_natDegree (bivarConstT (RingOps.ofField F) P') hP'_cne
          omega
        have hch_eq : children (pairEq (ip, vp)) = some (setCoeff ndp.1 d bd, P') := by
          change childAt ip vp = _
          rw [hchildAt_eq, hndp]; dsimp only; rw [hvp]
          exact ite_eq_left ⟨hP'_min, hP'_pl⟩
        obtain ⟨i', hi'⟩ := (mem_compactOpt_iff_of_fit hfit _).mpr ⟨pairEq (ip, vp), hch_eq⟩
        refine ⟨i', (setCoeff ndp.1 d bd, P'), hi', fun r hr => ?_, hP'_root⟩
        dsimp only [setCoeff]
        by_cases hrd : r.val = d
        · rw [ite_eq_left hrd]; exact congrArg p (Fin.ext hrd.symm)
        · rw [ite_eq_right hrd]; exact hndp_pref r (by omega)
  -- Final step at depth D
  obtain ⟨⟨hmem, _, hsum⟩, ip, ndp, hndp, hndp_pref, hndp_root⟩ := hinv_iter D le_rfl
  set leaves := sudanIter (RingOps.ofField F) h rs init D
  set finals : Fin (cap * L) → Option (Fin (D + 1) → F) := fun idx =>
    let u : Fin cap := ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
    let v : Fin L := ⟨idx.val % L, Nat.mod_lt _ hL⟩
    match leaves u with
    | none => none
    | some node =>
      match czRoots (RingOps.ofField F) h rs (bivarConstT (RingOps.ofField F) node.2) v with
      | none => none
      | some b =>
        if polyLen (RingOps.ofField F) (bivarEvalY (RingOps.ofField F) node.2 b) = 0 then
          some (setCoeff node.1 D b)
        else none
  have hext_eq : sudanExtract (RingOps.ofField F) (cap := cap) h rs P = compactOpt cap finals := rfl
  rw [hext_eq]
  let pairEqF : (Fin cap × Fin L) ≃ Fin (cap * L) :=
    { toFun := fun p => ⟨p.1.val * L + p.2.val, by
        have := p.1.isLt; have := p.2.isLt
        calc p.1.val * L + p.2.val < p.1.val * L + L := by omega
          _ = (p.1.val + 1) * L := by ring
          _ ≤ cap * L := Nat.mul_le_mul_right L (by omega)⟩
      invFun := fun idx => (⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩,
        ⟨idx.val % L, Nat.mod_lt _ hL⟩)
      left_inv := fun ⟨u, v⟩ => Prod.ext
        (Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt v.isLt, Nat.add_zero]))
        (Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]))
      right_inv := fun idx => Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]) }
  have hfin_at (u : Fin cap) (v : Fin L) :
      finals (pairEqF (u, v)) = match leaves u with
      | none => none
      | some node =>
        match czRoots (RingOps.ofField F) h rs (bivarConstT (RingOps.ofField F) node.2) v with
        | none => none
        | some b =>
          if polyLen (RingOps.ofField F) (bivarEvalY (RingOps.ofField F) node.2 b) = 0 then
            some (setCoeff node.1 D b)
          else none := by
    dsimp only [finals]
    have hfu : (⟨(pairEqF (u, v)).val / L, (Nat.div_lt_iff_lt_mul hL).mpr (pairEqF (u, v)).isLt⟩ : Fin cap) = u :=
      Fin.ext (by change (u.val * L + v.val) / L = u.val; rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt v.isLt, Nat.add_zero])
    have hfv : (⟨(pairEqF (u, v)).val % L, Nat.mod_lt _ hL⟩ : Fin L) = v :=
      Fin.ext (by change (u.val * L + v.val) % L = v.val; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt])
    rw [hfu, hfv]
  have hfit_fin : ((List.ofFn finals).filterMap id).length ≤ cap := by
    rw [filterMap_length_eq_sum, ← Equiv.sum_comp pairEqF, Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun u _ => ?_).trans (hsum.trans hcap)
    cases hlu : leaves u with
    | none => simp [hfin_at, hlu]
    | some node =>
      have hn_cne := (hmem u node hlu).2.2.2.1
      have hcz := czRoots_spec hh hcard rs (bivarConstT (RingOps.ofField F) node.2) hn_cne
      set S := (vecToPoly (bivarConstT (RingOps.ofField F) node.2)).roots.toFinset
      set rts := czRoots (RingOps.ofField F) h rs (bivarConstT (RingOps.ofField F) node.2)
      let V := Finset.univ.filter fun v : Fin L => (rts v).isSome
      have h1 : ∑ v : Fin L, (match finals (pairEqF (u, v)) with | none => 0 | some _ => 1) ≤ V.card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_subset (Finset.subset_univ V) fun v _ hv => by
          simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          cases hrt : rts v with
          | none => rw [hfin_at, hlu]; dsimp only; rw [show czRoots (RingOps.ofField F) h rs (bivarConstT (RingOps.ofField F) node.2) v = none from hrt]
          | some _ => rw [hrt] at hv; simp at hv]
        refine Finset.sum_le_sum fun v _ => ?_
        cases finals (pairEqF (u, v))
        · exact Nat.zero_le _
        · exact le_rfl
      have h2 : V.card ≤ S.card := by
        let g : Fin L → F := fun v => (rts v).getD 0
        rw [← Finset.card_image_of_injOn (f := g) fun v1 hv1 v2 hv2 he => by
          obtain ⟨x1, hx1⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv1).2
          obtain ⟨x2, hx2⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv2).2
          simp only [g, hx1, hx2, Option.getD_some] at he; subst he
          exact hcz.2.1 v1 v2 x1 hx1 hx2]
        refine Finset.card_le_card fun b hb => ?_
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv).2
        simpa [g, hx] using hcz.1 v x hx
      exact (Finset.sum_congr rfl fun v _ => by cases finals (pairEqF (u, v)) <;> rfl).trans_le
        (h1.trans (h2.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))))
  obtain ⟨hp_ex, _, _, hp_cne, _⟩ := hmem ip ndp hndp
  set bD := p ⟨D, Nat.lt_succ_self D⟩
  have hndp_C : (bivarToPoly ndp.2).eval (C bD) = 0 := by rwa [polyTail_last] at hndp_root
  have hbD_root : bD ∈ (vecToPoly (bivarConstT (RingOps.ofField F) ndp.2)).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hp_cne, IsRoot.def, bivarConstT_spec _ hK,
      show bD = (C bD).eval 0 from (eval_C).symm, ← bivarToPoly_eval_eval, hndp_C, eval_zero]
  obtain ⟨vp, hvp⟩ := (czRoots_spec hh hcard rs _ hp_cne).2.2 (hsep D le_rfl ndp.2 hp_ex) bD hbD_root
  have hpl0 : polyLen (RingOps.ofField F) (bivarEvalY (RingOps.ofField F) ndp.2 bD) = 0 := by
    rw [polyLen_eq_zero_iff, bivarEvalY_spec, hndp_C]
  have hset_eq : setCoeff ndp.1 D bD = p := by
    funext r; dsimp only [setCoeff]
    by_cases hr : r.val = D
    · rw [ite_eq_left hr]; exact congrArg p (Fin.ext hr.symm)
    · rw [ite_eq_right hr]; exact hndp_pref r (by omega)
  exact (mem_compactOpt_iff_of_fit hfit_fin p).mpr ⟨pairEqF (ip, vp), by
    rw [hfin_at, hndp]; dsimp only; rw [hvp]; dsimp only; rw [ite_eq_left hpl0, hset_eq]⟩

end SudanExtract

section SudanDecode

variable {F : Type} [Field F] [DecidableEq F]

/-- Deterministic separation condition for the bivariate polynomial constructed by
`sudanDecode` on a given sample array (independent of the CZ coins `rs`). -/
def SudanDecodeGood {m t : Nat} (D W h : Nat) (samples : Fin m → Option (F × F))
    (rs : Fin t → F) : Prop :=
  SudanTreeSep D h
    (unpackBivar (RingOps.ofField F) D W (gaussKernel (RingOps.ofField F) (interpMatrix (RingOps.ofField F) D W m samples)))
    rs

theorem sudanDecodeGood_fail_count [Fintype F] [CharP F 2] {D W m t h : Nat}
    (hD : 0 < D) (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    (samples : Fin m → Option (F × F)) :
    2 ^ t * eventCount (Fin t → F) (fun rs => ¬ SudanDecodeGood D W h samples rs) ≤
      (D + 1) * (W / D) ^ 2 * Fintype.card (Fin t → F) := by
  have h1 := sudanTreeSep_fail_count (t := t) hh hcard
    (unpackBivar_weighted hD (gaussKernel (RingOps.ofField F) (interpMatrix (RingOps.ofField F) D W m samples)))
    (Nat.lt_succ_self W) (Nat.succ_pos (W / D))
  rw [Nat.add_sub_cancel] at h1
  unfold SudanDecodeGood
  exact h1

/-- End-to-end Sudan decoding completeness over `𝔽_{2^h}`. -/
theorem sudanDecode_complete [Fintype F] [CharP F 2] {D W m t h : Nat}
    (hD : 0 < D) (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    (hm : m < (weightedMonomialList D W).length)
    (samples : Fin m → Option (F × F)) (rs : Fin t → F)
    (hgood : SudanDecodeGood D W h samples rs)
    {q : F[X]} (hq : q.natDegree ≤ D)
    (hits : Finset F) (hhits : W < hits.card)
    (hagree : ∀ x ∈ hits, ∃ r : Fin m, samples r = some (x, q.eval x)) :
    ∃ (i : Fin (W / D)) (p : Fin (D + 1) → F),
      sudanDecode (RingOps.ofField F) D W m t h rs samples i = some p ∧ vecToPoly p = q := by
  set ker := gaussKernel (RingOps.ofField F) (interpMatrix (RingOps.ofField F) D W m samples)
  set P := unpackBivar (RingOps.ofField F) D W ker
  obtain ⟨hker_ne, hker_zero⟩ := gaussKernel_spec hm (interpMatrix (RingOps.ofField F) D W m samples)
  have hP_supp : WeightedSupported D W P := unpackBivar_weighted hD ker
  have hP_ne : bivarToPoly P ≠ 0 := by
    obtain ⟨i, j, hij⟩ := unpackBivar_ne_zero hD hker_ne
    intro hz; exact hij ((bivarToPoly_eq_zero_iff P).mp hz i j)
  have hvan : (bivarToPoly P).eval q = 0 := by
    refine sudan_vanishing hP_supp hq hhits fun x hx => ?_
    obtain ⟨r, hr⟩ := hagree x hx
    rw [bivar_eval_eq_interp hD samples ker r x (q.eval x) hr]
    exact hker_zero r
  let p : Fin (D + 1) → F := fun i => q.coeff i.val
  have hp_eq : vecToPoly p = q := by
    ext k; rw [vecToPoly_coeff]
    by_cases hk : k < D + 1
    · rw [dite_eq_left hk]
    · rw [dite_eq_right hk]; exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  rw [← hp_eq] at hvan
  obtain ⟨i, hi⟩ := sudanExtract_spec hh hcard (Nat.lt_succ_self W) (Nat.succ_pos (W / D))
    (Nat.le_of_eq (Nat.add_sub_cancel _ 1)) hP_supp hP_ne rs hgood p hvan
  exact ⟨i, p, hi, hp_eq⟩

theorem filterUniqueRoot_ofField {D cap : Nat}
    (cands : Fin cap → Option (Fin (D + 1) → F)) (t₀ z : F) (p : Fin (D + 1) → F)
    (hmem : ∃ i, cands i = some p) (heval : (vecToPoly p).eval t₀ = z)
    (huniq : ∀ j q, cands j = some q → (vecToPoly q).eval t₀ = z → q = p) :
    filterUniqueRoot (RingOps.ofField F) cands t₀ z = some ((vecToPoly p).eval 0) := by
  have hp0 : p ⟨0, Nat.succ_pos D⟩ = (vecToPoly p).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, vecToPoly_coeff, dite_eq_left (Nat.succ_pos D)]
  rw [← hp0]
  unfold filterUniqueRoot
  dsimp only
  set matches_ : Fin cap → Option (Fin (D + 1) → F) := fun i =>
    match cands i with
    | none => none
    | some q => if (RingOps.ofField F).eq (polyEval (RingOps.ofField F) q t₀) z then some q else none
  have hm_iff : ∀ i q, matches_ i = some q ↔ cands i = some q ∧ (vecToPoly q).eval t₀ = z := by
    intro i q; dsimp only [matches_]
    cases cands i with
    | none => simp
    | some r =>
      dsimp only
      rw [polyEval_ofField]
      by_cases he : (vecToPoly r).eval t₀ = z
      · simp only [RingOps.ofField, decide_eq_true he, ↓reduceIte, Option.some.injEq, iff_self_and]
        rintro rfl; exact he
      · simp only [RingOps.ofField, decide_eq_false he, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          false_iff, Option.some.injEq, not_and]
        rintro rfl; exact he
  set uniq : Fin cap → Option (Fin (D + 1) → F) := fun i =>
    match matches_ i with
    | none => none
    | some q =>
      if findFirst (fun j : Fin cap =>
          if j.val < i.val then
            match matches_ j with
            | none => false
            | some r => (List.finRange (D + 1)).all fun d => (RingOps.ofField F).eq (q d) (r d)
          else false) = cap then some q else none
  let isDup (k : Fin cap) (r : Fin (D + 1) → F) : Fin cap → Bool := fun j =>
    if j.val < k.val then
      match matches_ j with
      | none => false
      | some s => (List.finRange (D + 1)).all fun d => (RingOps.ofField F).eq (r d) (s d)
    else false
  have hget : ∀ k q, uniq k = some q → matches_ k = some q ∧ ∀ l : Fin cap, l.val < k.val → matches_ l ≠ some q := by
    intro k q hk; dsimp only [uniq] at hk
    cases hmk : matches_ k with
    | none => rw [hmk] at hk; cases hk
    | some r =>
      rw [hmk] at hk; dsimp only at hk
      change (if findFirst (isDup k r) = cap then some r else none) = some q at hk
      by_cases hf : findFirst (isDup k r) = cap
      · rw [ite_eq_left hf, Option.some.injEq] at hk; subst hk
        refine ⟨rfl, fun l hlk hml => ?_⟩
        have hb := findFirst_before (isDup k r) l (by omega)
        dsimp only [isDup] at hb
        rw [ite_eq_left hlk, hml] at hb
        simp [RingOps.ofField] at hb
      · rw [ite_eq_right hf] at hk; cases hk
  have hu_nd : ((List.ofFn uniq).filterMap id).Nodup := by
    refine nodup_filterMap_of_inj fun i j q hi hj => ?_
    obtain ⟨hmi, hbi⟩ := hget i q hi
    obtain ⟨hmj, hbj⟩ := hget j q hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
    · exact hbj i hlt hmi
    · exact hbi j hgt hmj
  have hu_mem : ∀ q, q ∈ (List.ofFn uniq).filterMap id ↔ q = p := by
    intro q
    rw [List.mem_filterMap]
    constructor
    · intro hq
      obtain ⟨o, ho, hid⟩ := hq
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp ho
      cases o with
      | none => cases hid
      | some r0 =>
        cases hid
        dsimp only [uniq] at hi
        cases hmi : matches_ i with
        | none => rw [hmi] at hi; cases hi
        | some r =>
          rw [hmi] at hi; dsimp only at hi
          by_cases hf : findFirst (fun j : Fin cap =>
              if j.val < i.val then
                match matches_ j with
                | none => false
                | some s => (List.finRange (D + 1)).all fun d => (RingOps.ofField F).eq (r d) (s d)
              else false) = cap
          · rw [ite_eq_left hf, Option.some.injEq] at hi; subst hi
            obtain ⟨hc, he⟩ := (hm_iff i r).mp hmi
            exact huniq i r hc he
          · rw [ite_eq_right hf] at hi; cases hi
    · intro hqp
      have hne_set : (Finset.univ.filter fun i : Fin cap => matches_ i = some p).Nonempty := by
        obtain ⟨i, hi⟩ := hmem
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm_iff i p).mpr ⟨hi, heval⟩⟩⟩
      let i0 := (Finset.univ.filter fun i : Fin cap => matches_ i = some p).min' hne_set
      have hi0_m : matches_ i0 = some p := (Finset.mem_filter.mp (Finset.min'_mem _ hne_set)).2
      rw [hqp]
      refine ⟨some p, List.mem_ofFn.mpr ⟨i0, ?_⟩, rfl⟩
      dsimp only [uniq]; rw [hi0_m]
      have hf : findFirst (isDup i0 p) = cap := by
        apply Nat.le_antisymm (findFirst_le _)
        by_contra hlt
        have hlt' : findFirst (isDup i0 p) < cap := by omega
        have hs := findFirst_spec (isDup i0 p) hlt'
        set j : Fin cap := ⟨findFirst (isDup i0 p), hlt'⟩
        dsimp only [isDup] at hs
        by_cases hji : j.val < i0.val
        · rw [ite_eq_left hji] at hs
          cases hmj : matches_ j with
          | none => rw [hmj] at hs; cases hs
          | some r =>
            rw [hmj] at hs
            have hrp : r = p := by
              obtain ⟨hc, he⟩ := (hm_iff j r).mp hmj
              exact huniq j r hc he
            rw [hrp] at hmj
            have hle : i0 ≤ j := Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmj⟩)
            exact absurd hle (not_le_of_gt hji)
        · rw [ite_eq_right hji] at hs; cases hs
      exact ite_eq_left hf
  have hlist_eq : (List.ofFn uniq).filterMap id = [p] := by
    cases hl : (List.ofFn uniq).filterMap id with
    | nil => have := (hu_mem p).mpr rfl; rw [hl] at this; simp at this
    | cons a l =>
      have ha : a = p := (hu_mem a).mp (hl ▸ List.mem_cons_self)
      subst ha
      cases l with
      | nil => rfl
      | cons b _ =>
        have hb : b = a := ((hu_mem b).mp (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self))
        subst hb
        rw [hl] at hu_nd
        exact ((List.nodup_cons.mp hu_nd).1 List.mem_cons_self).elim
  change (match compactOpt 2 uniq ⟨0, by omega⟩, compactOpt 2 uniq ⟨1, by omega⟩ with | some q, none => some (q _) | _, _ => none) = _
  unfold compactOpt
  rw [hlist_eq]
  rfl

theorem filterUniqueRoot_spec_some {D cap : Nat}
    (cands : Fin cap → Option (Fin (D + 1) → F)) (t₀ z y : F)
    (h : filterUniqueRoot (RingOps.ofField F) cands t₀ z = some y) :
    ∃ (i : Fin cap) (p : Fin (D + 1) → F),
      cands i = some p ∧ (vecToPoly p).eval t₀ = z ∧ y = (vecToPoly p).eval 0 := by
  unfold filterUniqueRoot at h; dsimp only at h
  cases hc0 : compactOpt 2 _ ⟨0, by omega⟩ with
  | none => rw [hc0] at h; cases h
  | some p =>
    rw [hc0] at h
    cases hc1 : compactOpt 2 _ ⟨1, by omega⟩ with
    | some _ => rw [hc1] at h; cases h
    | none =>
      rw [hc1, Option.some.injEq] at h
      obtain ⟨i, hi⟩ := compactOpt_mem_of_some hc0
      cases hci : cands i with
      | none => rw [hci] at hi; cases hi
      | some q =>
        rw [hci] at hi; dsimp only at hi; rw [polyEval_ofField] at hi
        by_cases he : (vecToPoly q).eval t₀ = z
        · rw [show (RingOps.ofField F).eq ((vecToPoly q).eval t₀) z = true from decide_eq_true he,
            ite_eq_left rfl] at hi
          dsimp only at hi
          split at hi
          · cases hi
            have hp0 : p ⟨0, Nat.succ_pos D⟩ = (vecToPoly p).eval 0 := by
              rw [← coeff_zero_eq_eval_zero, vecToPoly_coeff, dite_eq_left (Nat.succ_pos D)]
            exact ⟨i, p, hci, he, h.symm.trans hp0⟩
          · cases hi
        · simp [RingOps.ofField, he] at hi

end SudanDecode

end NPOracle.WeakList
