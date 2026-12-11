import Theoretical.Games.GameComplexityG2Model
import Theoretical.Games.GameComplexityG1
import Theoretical.Games.GameComplexityNTM
import Theoretical.Rank.RankHierarchy
import Theoretical.Machines.BitOracle.BitTableSearch
import Theoretical.Machines.BitOracle.BitPowers

/-! Proofs for G2: exponential gap from `FeigeLovaszMIP`, arbitrary fixed
polynomial-factor `NEXP₂`-hard promise gap for global alternation rank,
non-approximability, bidirectional short NP certificate barriers, `NSUBEXP₂`
closure under polynomial-time reductions, and `NSUBEXP₂` separator barriers (§16, G.3). -/

namespace NPOracle.GameComplexity

open Turing StateTransition Polynomial ThresholdEncoding SATQueryCertificate
open BitEmit NondeterministicTime TodaExistential.Timed RawSATBatch ActualRankEncoding

theorem two_pow_clog_lt (m : Nat) (hm : 0 < m) : 2 ^ Nat.clog 2 m < 2 * m := by
  cases h : Nat.clog 2 m with
  | zero => omega
  | succ c =>
    have hlt : 2 ^ c < m := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
    rw [pow_succ']; omega

/-! ### 1. Reusable `BitEmit`, polynomial, and `InNP` helpers -/

theorem poly_mono (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h; simp only [eval_add]; exact Nat.add_le_add (hp h) (hq h)
  | monomial d c =>
    intro a b h; simp only [eval_monomial]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem poly_le_pow_add_two (p : Polynomial Nat) :
    ∃ d : Nat, 1 ≤ d ∧ ∀ n : Nat, p.eval n ≤ (n + 2) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d1, _, h1⟩ := hp; obtain ⟨d2, _, h2⟩ := hq
    refine ⟨max d1 d2 + 1, by omega, fun n => ?_⟩
    rw [eval_add, pow_succ]
    have e1 := (h1 n).trans (Nat.pow_le_pow_right (by omega) (le_max_left d1 d2))
    have e2 := (h2 n).trans (Nat.pow_le_pow_right (by omega) (le_max_right d1 d2))
    nlinarith
  | monomial k c =>
    refine ⟨k + c + 1, by omega, fun n => ?_⟩
    rw [eval_monomial]
    have hc : c ≤ (n + 2) ^ c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
    have hk : n ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have hmul := Nat.mul_le_mul hc hk
    rw [← pow_add] at hmul
    exact hmul.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem encodeNat_two_pow (k : Nat) : encodeNat (2 ^ k) = true :: List.replicate k false := by
  unfold encodeNat
  rw [Nat.size_pow]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_ofFn, binary_digit]
    cases i with
    | zero =>
      simp [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k))]
    | succ i =>
      simp only [List.length_cons, List.length_replicate, Nat.add_lt_add_iff_right] at hi2
      rw [List.getElem_cons_succ, List.getElem_replicate]
      rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show k + 1 - (i + 1) ≤ k by omega))]
      simp

theorem polyReduces_of_generator {L₁ L₂ : List Bool → Prop} (G : Generator)
    (h : ∀ x, L₁ x ↔ L₂ (G.generate x)) : PolyReduces L₁ L₂ :=
  ⟨G.generate, ⟨RawSATBatch.timedGenerator G⟩, h⟩

theorem generator_output_length (G : Generator) (x : List Bool) :
    (G.generate x).length ≤ G.queryClock.eval x.length :=
  IndexedGenerator.output_length G x

theorem polynomialVerifier_of_tests (verify : List Bool → List Bool → Bool)
    (h : Tests (fun d : List Bool × List Bool => frame d.1 d.2) (fun d => verify d.1 d.2)) :
    PolynomialVerifier verify := by
  obtain ⟨G, hG⟩ := h
  let T := RawSATBatch.timedGenerator G
  refine ⟨{
    tm := T.tm, inputAlphabet := T.inputAlphabet, outputAlphabet := T.outputAlphabet, time := T.time
    outputsFun := fun d => by
      have hr := T.outputsFun (frame d.1 d.2)
      change TM2OutputsInTime T.tm ((frame d.1 d.2).map T.inputAlphabet.symm)
        (some ((G.generate (frame d.1 d.2)).map T.outputAlphabet.symm)) (T.time.eval (frame d.1 d.2).length) at hr
      rwa [hG d] at hr }⟩

theorem inNP_of_computes_bool (f : List Bool → Bool) (hf : Computes fun w => [f w])
    {L : List Bool → Prop} (hL : ∀ w, L w ↔ f w = true) : InNP L := by
  apply Certificates.to_np
  refine ⟨0, fun x _ => f x, ?_, fun x => ?_⟩
  · apply polynomialVerifier_of_tests
    obtain ⟨hx, _⟩ := TodaExistential.Timed.read_frame
      (s := fun d : List Bool × List Bool => frame d.1 d.2) (w := Prod.fst) (r := Prod.snd) (Writes.input _)
    exact hx.map hf
  · simp [hL]

theorem computes_patchFinite (cut : Nat) (target : List Bool → List Bool)
    {f : List Bool → List Bool} (hf : Computes f) :
    Computes fun w => if w.length < cut then target w else f w := by
  have hsingle : ∀ (u out : List Bool) {g : List Bool → List Bool}, Computes g →
      Computes fun w => if w = u then out else g w := by
    intro u out g hg
    have ht := (Writes.input (id : List Bool → List Bool)).equalWord (Writes.fixed id u)
    exact ((Writes.branch ht (Writes.fixed id out) (Writes.from_function hg id)).eq fun w => by simp).computes
  have hlist : ∀ (us : List (List Bool)) {g : List Bool → List Bool}, Computes g →
      Computes fun w => if w ∈ us then target w else g w := by
    intro us; induction us with
    | nil => intro g hg; simpa using hg
    | cons u us ih =>
      intro g hg
      obtain ⟨G, hG⟩ := hsingle u (target u) (ih hg)
      exact ⟨G, funext fun w => (congrFun hG w).trans (by by_cases hw : w = u <;> simp [hw])⟩
  let allShort : List (List Bool) :=
    (List.range cut).flatMap fun m => (Finset.univ : Finset (Transcript m)).toList.map List.ofFn
  have hmem : ∀ w : List Bool, w ∈ allShort ↔ w.length < cut := by
    intro w
    simp only [allShort, List.mem_flatMap, List.mem_range, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨m, hm, _, hr⟩ => hr ▸ by simpa using hm, fun hw => ⟨w.length, hw, w.get, List.ofFn_get w⟩⟩
  obtain ⟨G, hG⟩ := hlist allShort hf
  exact ⟨G, funext fun w => (congrFun hG w).trans (by simp [hmem])⟩

theorem count_replicate {A : Type} {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) (b : Bool) : Writes s fun a => List.replicate (n a) b :=
  (Writes.loop hn (f := fun _ _ => [b]) (Writes.fixed _ [b])).eq fun a => by
    induction n a with
    | zero => rfl
    | succ k ih => simp [List.range_succ, ih, List.replicate_succ']

theorem binaryValue_eq_sum {m : Nat} (v : Transcript m) :
    binaryValue v = ∑ i : Fin m, if v i then 2 ^ (m - 1 - i.val) else 0 := by
  induction m with
  | zero => simp [binaryValue]
  | succ m ih =>
    rw [binaryValue, ih (fun j : Fin m => v j.succ), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ, Nat.sub_add_eq]
    cases v 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    · exact Finset.sum_congr rfl fun j _ => by rw [Nat.sub_right_comm]
    · exact congrArg (2 ^ m + ·) (Finset.sum_congr rfl fun j _ => by rw [Nat.sub_right_comm])

theorem powTwo_le_binaryValue_iff {m : Nat} (k : Nat) (v : Transcript m) :
    2 ^ k ≤ binaryValue v ↔ ∃ i : Fin m, v i = true ∧ k ≤ m - 1 - i.val := by
  rw [binaryValue_eq_sum]
  constructor
  · intro hge; by_contra hno; push Not at hno
    have hsum : ∀ (n : Nat) (f : Fin n → Bool),
        (∀ i : Fin n, f i = true → n - 1 - i.val < k) →
        (∑ i : Fin n, if f i then 2 ^ (n - 1 - i.val) else 0) < 2 ^ k := by
      intro n; induction n with
      | zero => intro _ _; simp
      | succ n ih =>
        intro f hf; rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ, Nat.sub_add_eq]
        cases h0 : f 0 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          have hsumEq : (∑ x : Fin n, if f x.succ = true then 2 ^ (n - x.val - 1) else 0) =
              ∑ j : Fin n, if f j.succ = true then 2 ^ (n - 1 - j.val) else 0 :=
            Finset.sum_congr rfl fun j _ => by rw [Nat.sub_right_comm]
          rw [hsumEq]
          exact ih (fun j => f j.succ) (fun j hj => by have := hf j.succ hj; simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.sub_add_eq] at this; omega)
        | true =>
          have hnk : n < k := by simpa [h0] using hf 0 h0
          have htl : (∑ j : Fin n, if f j.succ then 2 ^ (n - 1 - j.val) else 0) < 2 ^ n := by
            rw [← binaryValue_eq_sum]; exact binary_bound _
          have hpow : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hnk
          rw [pow_succ'] at hpow
          have hsumEq : (∑ x : Fin n, if f x.succ = true then 2 ^ (n - x.val - 1) else 0) =
              ∑ j : Fin n, if f j.succ = true then 2 ^ (n - 1 - j.val) else 0 :=
            Finset.sum_congr rfl fun j _ => by rw [Nat.sub_right_comm]
          simp only [↓reduceIte, hsumEq]; omega
    exact Nat.not_lt.mpr hge (hsum m v hno)
  · rintro ⟨i, hi, hki⟩
    calc 2 ^ k ≤ 2 ^ (m - 1 - i.val) := Nat.pow_le_pow_right (by decide) hki
      _ = (if v i = true then 2 ^ (m - 1 - i.val) else 0) := by simp [hi]
      _ ≤ ∑ j : Fin m, if v j = true then 2 ^ (m - 1 - j.val) else 0 :=
            Finset.single_le_sum (f := fun j : Fin m => if v j = true then 2 ^ (m - 1 - j.val) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem powTwoLeReadNat_tests {A : Type} {s : A → List Bool} {k : A → Nat} {bits : A → List Bool}
    (hk : Counts s k) (hb : Writes s bits) :
    Tests s fun a => decide (2 ^ k a ≤ readNat (bits a)) := by
  let len := fun a => (bits a).length
  have hlen : Counts s len := hb.length
  have col := Counts.column s len
  have bit := (hb.row len).bit col
  have exp := ((hlen.row len).sub (Counts.constant _ 1)).sub col
  exact (Tests.some hlen
      (fun a i => (bits a)[i.val]?.getD false && decide (k a ≤ (bits a).length - 1 - i.val))
      (bit.and ((hk.row len).le exp))).same fun a => Bool.eq_iff_iff.mpr <| by
    have h1 := powTwo_le_binaryValue_iff (k a) (bits a).get
    simp only [readNat, h1, Bool.and_eq_true, decide_eq_true_eq, len]
    constructor
    · rintro ⟨i, hi, hki⟩; exact ⟨i, by simpa [i.isLt] using hi, hki⟩
    · rintro ⟨i, hi, hki⟩; exact ⟨i, by simpa [i.isLt] using hi, hki⟩

theorem frameWords_writes {A : Type} {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) (ws : ∀ a, Fin (n a) → List Bool)
    (hw : Writes (rowInput s n) fun z => ws z.1 z.2) :
    Writes s fun a => RawSATBatch.frameWords (List.ofFn (ws a)) := by
  have body := Writes.rows hn (fun a i => unary (ws a i).length ++ ws a i) (hw.length.unary.append hw)
  exact (hn.unary.append body).eq fun a => by
    simp [RawSATBatch.frameWords, List.ofFn_eq_map, List.flatMap_map]

/-! ### 2. `NSUBEXP₂` and closure under polynomial-time reductions -/

private theorem filter_range_lt (b : Nat) (p : Nat → Bool) (m : Nat) (hmb : m ≤ b)
    (hp : ∀ i, i < b → (p i = true ↔ i < m)) : ((List.range b).filter p).length = m := by
  induction b generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; simp
  | succ b ih =>
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    by_cases h : m ≤ b
    · have hpb : p b = false := by
        cases e : p b with | false => rfl | true => exact absurd ((hp b (Nat.lt_succ_self b)).mp e) (by omega)
      simp [hpb, ih m h (fun i hi => hp i (Nat.lt_succ_of_lt hi))]
    · have hme : m = b + 1 := by omega
      subst hme
      have hpb : p b = true := (hp b (Nat.lt_succ_self b)).mpr (Nat.lt_succ_self b)
      have hih : (List.filter p (List.range b)).length = b :=
        ih b le_rfl (fun i hi => by
          have := hp i (Nat.lt_succ_of_lt hi)
          exact ⟨fun _ => hi, fun _ => this.mpr (by omega)⟩)
      simp [hpb, hih]

theorem nthRootCeil_spec (n k : Nat) (hk : 0 < k) :
    n ≤ (nthRootCeil n k) ^ k ∧ ∀ m : Nat, n ≤ m ^ k → nthRootCeil n k ≤ m := by
  classical
  have hex : ∃ m : Nat, m ≤ n ∧ n ≤ m ^ k := ⟨n, le_rfl, Nat.le_self_pow hk.ne' n⟩
  let r := Nat.find hex
  have hr : r ≤ n ∧ n ≤ r ^ k := Nat.find_spec hex
  have hmin : ∀ m, m < r → m ^ k < n := fun m hm =>
    Nat.lt_of_not_ge fun hge => Nat.find_min hex hm ⟨by omega, hge⟩
  have heq : nthRootCeil n k = r := by
    apply filter_range_lt (n + 1) _ r (by omega)
    intro i _; simp only [decide_eq_true_eq]
    exact ⟨fun h => by by_contra hnr; exact Nat.not_lt.mpr (hr.2.trans (Nat.pow_le_pow_left (by omega) k)) h, hmin i⟩
  rw [heq]
  exact ⟨hr.2, fun m hm => by by_contra hlt; exact Nat.not_lt.mpr hm (hmin m (by omega))⟩

theorem nthRootCeil_one (n : Nat) : nthRootCeil n 1 = n :=
  Nat.le_antisymm ((nthRootCeil_spec n 1 Nat.zero_lt_one).2 n (by simp))
    (by simpa using (nthRootCeil_spec n 1 Nat.zero_lt_one).1)

theorem nthRootCeil_counts {A : Type} {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) (k : Nat) : Counts s fun a => nthRootCeil (n a) k := by
  have powK : ∀ (j : Nat) {B : Type} {t : B → List Bool} {u : B → Nat},
      Counts t u → Counts t fun b => (u b) ^ j := by
    intro j; induction j with
    | zero => intro _ _ _ _; simpa using Counts.constant _ 1
    | succ j ih => intro _ _ _ hu; exact ((ih hu).mul hu).same fun _ => (pow_succ _ _).symm
  have n1 := hn.add (Counts.constant s 1)
  have col := Counts.column s fun a => n a + 1
  have lt := (powK k col).lt (hn.row _)
  exact (n1.filter (fun a i => decide (i.val ^ k < n a)) lt).same fun a => by
    unfold nthRootCeil
    have hsum : ∀ (m : Nat) (p : Nat → Bool),
        (∑ i : Fin m, if p i.val then 1 else 0) = ((List.range m).filter p).length := by
      intro m p; induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih, List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        by_cases hpm : p m = true <;> simp [hpm]
    exact hsum (n a + 1) (fun m => decide (m ^ k < n a))

theorem nsubexp_subset_nexp {L : List Bool → Prop} (h : NSUBEXP₂ L) : NEXP₂ L := by
  obtain ⟨c, M, hM⟩ := h 1 Nat.zero_lt_one
  exact ⟨X + C c, M, fun x => by simpa [nthRootCeil_one] using hM x⟩

private theorem poly_le_pow_nthRoot (q : Polynomial Nat) (k : Nat) (hk : 0 < k) :
    ∃ c : Nat, ∀ n : Nat, q.eval n ≤ 2 ^ (nthRootCeil n k + c) := by
  obtain ⟨C0, hC0⟩ := Diagonal.dominates (q.comp (X ^ k))
  refine ⟨C0 + q.eval (C0 ^ k), fun n => ?_⟩
  set r := nthRootCeil n k
  have hnr : n ≤ r ^ k := (nthRootCeil_spec n k hk).1
  by_cases hr : C0 ≤ r
  · calc q.eval n ≤ q.eval (r ^ k) := poly_mono q hnr
      _ = (q.comp (X ^ k)).eval r := by simp [eval_comp]
      _ ≤ 2 ^ r := hC0 r hr
      _ ≤ 2 ^ (r + (C0 + q.eval (C0 ^ k))) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hle : q.eval n ≤ q.eval (C0 ^ k) := poly_mono q (hnr.trans (Nat.pow_le_pow_left (by omega) k))
    exact hle.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem acceptsWithin_mono (M : Machine) (x : List Bool) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    M.acceptsWithin x t₁ → M.acceptsWithin x t₂ := by
  rintro ⟨c, t, rt, ht, hl, ha⟩; exact ⟨c, t, rt, ht.trans h, hl, ha⟩

private theorem acceptsWithin_empty (M : Machine) (hE : IsEmpty M.Choice) (x : List Bool) (t : Nat) :
    ¬ M.acceptsWithin x t := by
  rintro ⟨c, n, rn, _, hl, _⟩
  cases rn with
  | refl => simp [Machine.start, initList] at hl
  | step ch _ _ => exact hE.false ch

private theorem ntime_false (t : Nat → Nat) : NTIME₂ t fun _ => False := by
  let B : FinTM2 := {
    K := Unit, Γ := fun _ => Bool, Λ := Unit, σ := Unit
    k₀ := (), k₁ := (), main := (), initialState := ()
    Γk₀Fin := inferInstance, m := fun _ => .halt }
  refine ⟨⟨B, fun _ => inferInstance, Equiv.refl Bool, PEmpty, inferInstance,
    fun ch => ch.elim, fun _ => false⟩, fun x => ?_⟩
  simp only [false_iff]
  exact acceptsWithin_empty _ (⟨PEmpty.elim⟩ : IsEmpty PEmpty) x _

private theorem add_two_pow_ge (r m : Nat) (hm : 0 < m) : r ^ m + 2 ≤ (r + 2) ^ m := by
  cases m with
  | zero => omega
  | succ m =>
    clear hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      have h1 : (r ^ (m + 1) + 2) * (r + 2) ≤ (r + 2) ^ (m + 1) * (r + 2) := Nat.mul_le_mul_right _ ih
      have h2 : r ^ (m + 1) * r + 2 ≤ (r ^ (m + 1) + 2) * (r + 2) := by
        calc r ^ (m + 1) * r + 2 ≤ r ^ (m + 1) * r + 2 * (r ^ (m + 1) + r + 2) := by omega
          _ = (r ^ (m + 1) + 2) * (r + 2) := by ring
      exact h2.trans h1

theorem nsubexp_closed_under_generator {L₁ L₂ : List Bool → Prop} (G : Generator)
    (hred : ∀ x, L₁ x ↔ L₂ (G.generate x)) (h₂ : NSUBEXP₂ L₂) : NSUBEXP₂ L₁ := by
  obtain ⟨d, hd, hGd⟩ := poly_le_pow_add_two G.queryClock
  intro k hk
  have hk2 : 0 < 2 * k := by omega
  have hdk : 0 < 2 * d * k := by positivity
  obtain ⟨c', M, hM⟩ := h₂ (2 * d * k) hdk
  by_cases hne : Nonempty M.Choice
  · have hPrepW : Writes (id : List Bool → List Bool)
        (fun x => unary (nthRootCeil (G.generate x).length (2 * d * k) + c') ++ G.generate x) :=
      have hG : Writes (id : List Bool → List Bool) G.generate := ⟨G, fun _ => rfl⟩
      ((nthRootCeil_counts hG.length (2 * d * k)).add (Counts.constant id c')).unary.append hG
    obtain ⟨A, hA⟩ := hPrepW
    let Av : Verifier := Branch.restricted A
    obtain ⟨N, hN⟩ := ntime_precompose_pow2 Av M
    let overhead : Polynomial Nat :=
      A.clock + (G.queryClock + C (c' + 1)) + C 2 * G.queryClock + C 5
    obtain ⟨cO, hcO⟩ := poly_le_pow_nthRoot overhead k hk
    let cFin := max cO (2 * c' + 9) + 1
    refine ⟨cFin, N, fun x => ?_⟩
    set n := x.length
    set y := G.generate x
    set e := nthRootCeil y.length (2 * d * k) + c'
    set r := nthRootCeil n k
    set r2 := nthRootCeil n (2 * k)
    let F := RawSATBatch.timedGenerator A
    obtain ⟨cf, rF, heq⟩ := FiniteControl.realize F.tm F.inputAlphabet F.outputAlphabet x
      (haltList F.tm ((A.generate x).map F.outputAlphabet.symm)) (F.outputsFun x)
    have hhalt : cf.l = none := congrArg (fun z : F.tm.Cfg => z.l) heq
    have hvar : cf.var = Av.tm.initialState := congrArg (fun z : F.tm.Cfg => z.var) heq
    have hstk : cf = haltList Av.tm ((unary e ++ y).map Av.output.symm) := by
      rcases cf with ⟨l, v, stk⟩
      simp only at hhalt hvar; subst hhalt; subst hvar
      unfold haltList; congr 1; funext slot
      have hslot := congrArg (fun z : F.tm.Cfg => z.stk slot) heq
      change (FiniteControl.erase ⟨none, Av.tm.initialState, stk⟩).stk slot =
        (haltList F.tm ((A.generate x).map F.outputAlphabet.symm)).stk slot at hslot
      have hAx : A.generate x = unary e ++ y := hA x
      by_cases hs : (slot : F.tm.K) = F.tm.k₁
      · subst hs
        rw [BitMachineCompose.halt_at, hAx] at hslot
        change (stk Av.tm.k₁).map Subtype.val = (unary e ++ y).map F.outputAlphabet.symm at hslot
        simp only [show F.tm.k₁ = Av.tm.k₁ from rfl, dite_true]
        apply List.map_injective_iff.mpr (@Subtype.val_injective _ (fun z =>
          Sigma.mk F.tm.k₁ z ∈ FiniteControl.pool F.tm F.inputAlphabet F.outputAlphabet))
        erw [List.map_map]; exact hslot
      · have hslot' : (FiniteControl.erase ⟨none, Av.tm.initialState, stk⟩).stk slot = [] :=
          hslot.trans (by unfold haltList; dsimp only; split <;> [exact (hs ‹_›).elim; rfl])
        change (stk slot).map Subtype.val = [] at hslot'
        split
        · next he => exact (hs he).elim
        · exact List.map_eq_nil_iff.mp hslot'
    rw [hstk] at rF
    obtain ⟨hFwd, hBwd⟩ := hN x y e (A.clock.eval n) rF
    have hr2_le : r2 ≤ r / 2 + 1 := by
      apply (nthRootCeil_spec n (2 * k) hk2).2
      have hnr : n ≤ r ^ k := (nthRootCeil_spec n k hk).1
      have hrs : r ≤ (r / 2 + 1) ^ 2 := by
        have := Nat.div_add_mod r 2; have := Nat.mod_lt r (by decide : 0 < 2); nlinarith
      calc n ≤ r ^ k := hnr
        _ ≤ ((r / 2 + 1) ^ 2) ^ k := Nat.pow_le_pow_left hrs k
        _ = (r / 2 + 1) ^ (2 * k) := by rw [← pow_mul]
    have he_le : e ≤ r2 + 2 + c' := by
      have hy : y.length ≤ (n + 2) ^ d := (generator_output_length G x).trans (hGd n)
      have hn2 : n + 2 ≤ (r2 + 2) ^ (2 * k) :=
        (Nat.add_le_add_right (nthRootCeil_spec n (2 * k) hk2).1 2).trans (add_two_pow_ge r2 (2 * k) hk2)
      have hroot : nthRootCeil y.length (2 * d * k) ≤ r2 + 2 := by
        apply (nthRootCeil_spec y.length (2 * d * k) hdk).2
        calc y.length ≤ (n + 2) ^ d := hy
          _ ≤ ((r2 + 2) ^ (2 * k)) ^ d := Nat.pow_le_pow_left hn2 d
          _ = (r2 + 2) ^ (2 * d * k) := by rw [← pow_mul, show 2 * k * d = 2 * d * k by ring]
      omega
    have he_y : e ≤ y.length + c' + 1 := by
      have : nthRootCeil y.length (2 * d * k) ≤ y.length :=
        (nthRootCeil_spec y.length (2 * d * k) hdk).2 y.length (Nat.le_self_pow hdk.ne' _)
      omega
    have hOverLe : A.clock.eval n + e + 2 * y.length + 5 ≤ 2 ^ (r + cO) := by
      have hy : y.length ≤ G.queryClock.eval n := generator_output_length G x
      have : A.clock.eval n + e + 2 * y.length + 5 ≤ overhead.eval n := by
        simp only [overhead, eval_add, eval_mul, eval_C]
        change A.clock.eval n + e + 2 * y.length + 5 ≤ A.clock.eval n + (G.queryClock.eval n + (c' + 1)) + 2 * G.queryClock.eval n + 5
        omega
      exact this.trans (hcO n)
    have hLinPow : ∀ m : Nat, 2 * m + 5 ≤ 2 ^ (m + 3) := by
      intro m; induction m with
      | zero => decide
      | succ m ih => rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ']; omega
    have hSimLe : (2 * e + 5) * 2 ^ e ≤ 2 ^ (r + (2 * c' + 9)) := by
      calc (2 * e + 5) * 2 ^ e ≤ 2 ^ (e + 3) * 2 ^ e := Nat.mul_le_mul_right _ (hLinPow e)
        _ = 2 ^ (2 * e + 3) := by rw [← pow_add, show e + 3 + e = 2 * e + 3 by omega]
        _ ≤ 2 ^ (r + (2 * c' + 9)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hTot : A.clock.eval n + e + 2 * y.length + 5 + (2 * e + 5) * 2 ^ e ≤ 2 ^ (r + cFin) := by
      have h1 : 2 ^ (r + cO) ≤ 2 ^ (r + max cO (2 * c' + 9)) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (r + (2 * c' + 9)) ≤ 2 ^ (r + max cO (2 * c' + 9)) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (r + cFin) = 2 * 2 ^ (r + max cO (2 * c' + 9)) := by
        simp only [cFin, show r + (max cO (2 * c' + 9) + 1) = (r + max cO (2 * c' + 9)) + 1 by omega, pow_succ']
      omega
    exact (hred x).trans ((hM y).trans ⟨fun hm => acceptsWithin_mono N x hTot (hFwd hm), hBwd _⟩)
  · have hEmpty : IsEmpty M.Choice := not_nonempty_iff.mp hne
    have hF : L₁ = fun _ => False := funext fun x => propext <| by
      rw [hred x, hM, iff_false]; exact acceptsWithin_empty M hEmpty _ _
    exact ⟨0, hF ▸ ntime_false _⟩

theorem no_nsubexp_sep_of_nexp_hard (hSep : NExpNotNSubexp) {P : PromiseProblem}
    (hHard : ∀ L, NEXP₂ L → PolyManyOnePromiseReduction L P) :
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S P) ∧
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S P.swap) := by
  have reduceSub : ∀ {Q : PromiseProblem} (L S : List Bool → Prop),
      PolyManyOnePromiseReduction L Q → NSUBEXP₂ S → SeparatesPromise S Q → NSUBEXP₂ L := by
    rintro Q L S ⟨G, hG⟩ hS ⟨hSY, hSN⟩
    exact nsubexp_closed_under_generator G (fun x =>
      ⟨fun hx => hSY _ ((hG x).1 hx), fun hs => by by_contra hnx; exact hSN _ ((hG x).2 hnx) hs⟩) hS
  constructor
  · rintro ⟨S, hS, hsep⟩
    obtain ⟨L, hL, hnS⟩ := hSep
    exact hnS (reduceSub L S (hHard L hL) hS hsep)
  · rintro ⟨S, hS, hsep⟩
    have hComp : ∀ L, NEXP₂ L → NSUBEXP₂ fun x => ¬ L x := by
      intro L hL
      obtain ⟨G, hG⟩ := hHard L hL
      exact reduceSub (fun x => ¬ L x) S
        ⟨G, fun x => ⟨(hG x).2, fun hnn => (hG x).1 (not_not.mp hnn)⟩⟩ hS hsep
    obtain ⟨L, hL, hnS⟩ := hSep
    have hnot : NSUBEXP₂ fun x => ¬ L x := hComp L hL
    have hnn : NSUBEXP₂ fun x => ¬ ¬ L x := hComp _ (nsubexp_subset_nexp hnot)
    exact hnS (by simpa only [not_not] using hnn)

/-! ### 3. Generic G2/G4 barrier lemmas -/

theorem no_short_np_certs_of_nexp_hard {P : PromiseProblem}
    (hHard : ∀ L, NEXP₂ L → PolyManyOnePromiseReduction L P) :
    ¬ HasShortPromiseCertificates P ∧ ¬ HasShortPromiseCertificates P.swap := by
  have reduceNP : ∀ {Q : PromiseProblem} (L : List Bool → Prop),
      PolyManyOnePromiseReduction L Q → HasShortPromiseCertificates Q → InNP L := by
    rintro Q L ⟨G, hG⟩ ⟨bound, verify, hv, hyes, hno⟩
    apply Certificates.to_np
    let T := RawSATBatch.timedGenerator G
    let B := bound.comp (BitMachineCompose.sizeBound T)
    refine ⟨B, fun x w => verify (G.generate x) (w.take (bound.eval (G.generate x).length)),
      hv.precompose_bounded T bound, fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨cert, hc, hacc⟩ := hyes _ ((hG x).1 hx)
      have hlen : cert.length ≤ B.eval x.length := by
        simp only [B, eval_comp]
        exact hc.trans (poly_mono bound (BitMachineCompose.output_length T x))
      exact ⟨cert, hlen, by dsimp only; rwa [List.take_of_length_le hc]⟩
    · rintro ⟨w, _, hacc⟩
      by_contra hnx
      have hf := hno _ ((hG x).2 hnx) (w.take (bound.eval (G.generate x).length)) (List.length_take_le _ _)
      exact Bool.noConfusion (hacc.symm.trans hf)
  constructor
  · intro hcert
    obtain ⟨L, hL, hnNP⟩ := Diagonal.np_strict.2
    exact hnNP (reduceNP L (hHard L hL) hcert)
  · intro hcert
    have hComp : ∀ L, NEXP₂ L → InNP fun x => ¬ L x := by
      intro L hL
      obtain ⟨G, hG⟩ := hHard L hL
      exact reduceNP (fun x => ¬ L x) ⟨G, fun x => ⟨(hG x).2, fun hnn => (hG x).1 (not_not.mp hnn)⟩⟩ hcert
    obtain ⟨L, hL, hnNP⟩ := Diagonal.np_strict.2
    have hnot : InNP fun x => ¬ L x := hComp L hL
    have hnn : InNP fun x => ¬ ¬ L x := hComp _ (Diagonal.np_strict.1 _ hnot)
    exact hnNP (by simpa only [not_not] using hnn)

/-! ### 4. G2 main theorems -/

private theorem gap_of_mip_generator {L : List Bool → Prop} (proto : MIPProtocol L) :
    ∃ G : Generator, ∀ x : List Bool,
      G.generate x = GlobalRankEncoding.encodeInstance (compileGame (proto.game x) (2 ^ ((proto.game x).r + 1))) := by
  obtain ⟨C, hC, _, _⟩ := compileGame_polytime
  have hGame : Writes (id : List Bool → List Bool) (fun x => encodeGame (proto.game x)) :=
    ⟨proto.compile, proto.compile_eq⟩
  obtain ⟨hr, _⟩ := Writes.splitUnary (n := fun x => (proto.game x).r)
    (w := fun x => unary (proto.game x).q₁ ++ (unary (proto.game x).q₂ ++ (unary (proto.game x).a₁ ++ (unary (proto.game x).a₂ ++
      frame (frameWords (List.ofFn fun j => encodeCircuit ((proto.game x).question₁ j)))
        (frame (frameWords (List.ofFn fun j => encodeCircuit ((proto.game x).question₂ j))) (encodeCircuit (proto.game x).accept))))))
    (hGame.eq fun x => by unfold encodeGame; simp only [List.append_assoc])
  have hK : Writes (id : List Bool → List Bool) (fun x => encodeNat (2 ^ ((proto.game x).r + 1))) :=
    ((Writes.fixed id [true]).append (count_replicate (hr.add (Counts.constant id 1)) false)).eq fun x => by
      simp [encodeNat_two_pow]
  have hAll := (hGame.pair hK).map (show Computes C.generate from ⟨C, rfl⟩)
  obtain ⟨G, hG⟩ := hAll
  exact ⟨G, fun x => (hG x).trans (hC (proto.game x) _)⟩

theorem g2_exp_gap_of_mip {L : List Bool → Prop} (proto : MIPProtocol L) :
    ∃ G : Generator,
      ∀ x : List Bool,
        let gx := proto.game x
        let I := compileGame gx (2 ^ (gx.r + 1))
        G.generate x = GlobalRankEncoding.encodeInstance I ∧
        (L x → IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) (2 ^ (gx.r + 1))) ∧
        (¬ L x → ∀ a, RankAtLeast I.signs.graph I.outputCircuit.eval (topSystem I.queries) a →
          2 ^ x.length * a < 2 ^ (gx.r + 1)) := by
  obtain ⟨G, hG⟩ := gap_of_mip_generator proto
  refine ⟨G, fun x => ⟨hG x, fun hx => ?_, fun hnx a ha => ?_⟩⟩
  · have h := compileGame_rank (proto.game x) (2 ^ ((proto.game x).r + 1)) _ (proto.complete x hx)
    rwa [show 2 * 2 ^ (proto.game x).r = 2 ^ ((proto.game x).r + 1) by rw [pow_succ']] at h
  · have hM := (proto.game x).optimalCount_spec
    have hrk := compileGame_rank (proto.game x) (2 ^ ((proto.game x).r + 1)) _ hM
    have hle : a ≤ 2 * (proto.game x).optimalCount := hrk.2 a ha
    have hs := proto.sound x hnx _ hM
    rw [pow_succ']
    calc 2 ^ x.length * a ≤ 2 ^ x.length * (2 * (proto.game x).optimalCount) := Nat.mul_le_mul_left _ hle
      _ = 2 * (2 ^ x.length * (proto.game x).optimalCount) := by ring
      _ < 2 * 2 ^ (proto.game x).r := Nat.mul_lt_mul_of_pos_left hs (by decide)

theorem g2_exp_gap (hMIP : FeigeLovaszMIP) {L : List Bool → Prop} (hL : NEXP₂ L) :
    ∃ (G : Generator),
      ∀ x : List Bool, ∃ gx : SuccinctGame,
        let I := compileGame gx (2 ^ (gx.r + 1))
        G.generate x = GlobalRankEncoding.encodeInstance I ∧
        (L x → IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) (2 ^ (gx.r + 1))) ∧
        (¬ L x → ∀ a, RankAtLeast I.signs.graph I.outputCircuit.eval (topSystem I.queries) a →
          2 ^ x.length * a < 2 ^ (gx.r + 1)) := by
  obtain ⟨proto⟩ := hMIP L hL
  obtain ⟨G, hG⟩ := g2_exp_gap_of_mip proto
  exact ⟨G, fun x => ⟨proto.game x, hG x⟩⟩

theorem trivialGlobal_mem (p : Polynomial Nat) :
    (globalRankGap p).yes (GlobalRankEncoding.encodeInstance trivialGlobalYes) ∧
    (globalRankGap p).no (GlobalRankEncoding.encodeInstance trivialGlobalNo) := by
  constructor
  · refine ⟨trivialGlobalYes, GlobalRankEncoding.readInstance_encode _, ?_⟩
    exact (rank_certificate _ _ _ (fun _ _ _ _ _ => trivial) 0).mpr
      ⟨fun _ => zeroTranscript 0, rfl, fun j => j.elim0, fun _ _ h => by omega, fun _ i => i.elim0⟩
  · refine ⟨trivialGlobalNo, GlobalRankEncoding.readInstance_encode _, fun a ha => ?_⟩
    have hlt := rank_bound (fun _ _ _ _ _ => trivial) ha
    simp only [trivialGlobalNo, pow_zero] at hlt ⊢
    have : a = 0 := by omega
    simp [this]

theorem poly_factor_gap_of_generator {L : List Bool → Prop} {P : PromiseProblem}
    (G : Generator) (cut : Nat) (yesBits noBits : List Bool)
    (hYes : P.yes yesBits) (hNo : P.no noBits)
    (hLarge : ∀ x : List Bool, cut ≤ x.length → (L x → P.yes (G.generate x)) ∧ (¬ L x → P.no (G.generate x))) :
    PolyManyOnePromiseReduction L P := by
  classical
  obtain ⟨H, hH⟩ := computes_patchFinite cut (fun w => if L w then yesBits else noBits)
    (show Computes G.generate from ⟨G, rfl⟩)
  refine ⟨H, fun x => ?_⟩
  rw [congrFun hH x]
  by_cases hlt : x.length < cut
  · simp only [hlt, ↓reduceIte]
    exact ⟨fun hx => by simpa [hx] using hYes, fun hnx => by simpa [hnx] using hNo⟩
  · simp only [hlt, ↓reduceIte]
    exact hLarge x (Nat.le_of_not_lt hlt)

theorem g2_poly_factor_gap (hMIP : FeigeLovaszMIP) (p : Polynomial Nat)
    {L : List Bool → Prop} (hL : NEXP₂ L) :
    PolyManyOnePromiseReduction L (globalRankGap p) := by
  obtain ⟨G, hG⟩ := g2_exp_gap hMIP hL
  let q : Polynomial Nat := (p.comp G.queryClock + C 1) ^ 2
  obtain ⟨cut, hcut⟩ := Diagonal.dominates q
  obtain ⟨hY, hN⟩ := trivialGlobal_mem p
  refine poly_factor_gap_of_generator G cut _ _ hY hN fun x hx => ?_
  obtain ⟨gx, hEq, hYes, hNo⟩ := hG x
  refine ⟨fun hlx => ⟨_, hEq ▸ GlobalRankEncoding.readInstance_encode _, (hYes hlx).1⟩,
    fun hnlx => ⟨_, hEq ▸ GlobalRankEncoding.readInstance_encode _, fun a ha => ?_⟩⟩
  have hlen : (G.generate x).length ≤ G.queryClock.eval x.length := generator_output_length G x
  have hfac : max 1 (p.eval (G.generate x).length) ≤ (p.comp G.queryClock).eval x.length + 1 := by
    rw [eval_comp]; have : p.eval (G.generate x).length ≤ p.eval (G.queryClock.eval x.length) := poly_mono p hlen; omega
  have hsq : (max 1 (p.eval (G.generate x).length)) ^ 2 ≤ 2 ^ x.length :=
    (Nat.pow_le_pow_left hfac 2).trans (by simpa [q, eval_pow, eval_add, eval_C] using hcut x.length hx)
  exact (Nat.mul_le_mul_right a hsq).trans_lt (hNo hnlx a ha)

theorem no_poly_approx_of_exp_gap {L : List Bool → Prop}
    (G : Generator) (rFn : List Bool → Nat) (hr : Counts (id : List Bool → List Bool) rFn)
    (p : Polynomial Nat) (F : Generator)
    (hYes : ∀ x, L x → 2 ^ (rFn x + 1) ≤ p.eval (G.generate x).length * readNat (F.generate (G.generate x)))
    (hEx : ∀ x, ¬ L x → ∃ a, readNat (F.generate (G.generate x)) ≤ p.eval (G.generate x).length * a ∧
      2 ^ x.length * a < 2 ^ (rFn x + 1)) :
    InNP L := by
  classical
  let q : Polynomial Nat := C 2 * (p.comp G.queryClock + C 1) ^ 2
  obtain ⟨cut, hcut⟩ := Diagonal.dominates q
  have hG : Writes (id : List Bool → List Bool) G.generate := ⟨G, fun _ => rfl⟩
  have hOut : Writes (id : List Bool → List Bool) (fun x => F.generate (G.generate x)) :=
    hG.map ⟨F, rfl⟩
  have hb : Counts (id : List Bool → List Bool) (fun x => Nat.clog 2 (p.eval (G.generate x).length + 1)) :=
    ((hG.length.eval p).add (Counts.constant id 1)).clog
  have hk : Counts (id : List Bool → List Bool) (fun x => rFn x + 1 - Nat.clog 2 (p.eval (G.generate x).length + 1)) :=
    (hr.add (Counts.constant id 1)).sub hb
  have htest := powTwoLeReadNat_tests hk hOut
  let raw (x : List Bool) : Bool := decide (2 ^ (rFn x + 1 - Nat.clog 2 (p.eval (G.generate x).length + 1)) ≤ readNat (F.generate (G.generate x)))
  have hPatch := computes_patchFinite cut (fun w => [decide (L w)]) (htest.computes)
  let dec (x : List Bool) : Bool := if x.length < cut then decide (L x) else raw x
  refine inNP_of_computes_bool dec (by
    obtain ⟨H, hH⟩ := hPatch
    exact ⟨H, funext fun w => (congrFun hH w).trans (by by_cases h : w.length < cut <;> simp [dec, raw, h])⟩) fun x => ?_
  by_cases hlt : x.length < cut
  · simp [dec, hlt]
  · simp only [dec, hlt, ↓reduceIte, raw, decide_eq_true_eq]
    have hx : cut ≤ x.length := Nat.le_of_not_lt hlt
    set s := (G.generate x).length
    set b := Nat.clog 2 (p.eval s + 1)
    set est := readNat (F.generate (G.generate x))
    have hpb : p.eval s + 1 ≤ 2 ^ b := Nat.le_pow_clog (by decide) _
    have hb2 : 2 ^ b < 2 * (p.eval s + 1) := two_pow_clog_lt (p.eval s + 1) (Nat.succ_pos _)
    have hlen : s ≤ G.queryClock.eval x.length := generator_output_length G x
    have hqle : 2 * (p.eval s + 1) ^ 2 ≤ 2 ^ x.length := by
      have hp : p.eval s + 1 ≤ (p.comp G.queryClock).eval x.length + 1 := by
        rw [eval_comp]; exact Nat.add_le_add_right (poly_mono p hlen) 1
      calc 2 * (p.eval s + 1) ^ 2 ≤ 2 * ((p.comp G.queryClock).eval x.length + 1) ^ 2 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp 2)
        _ = q.eval x.length := by simp [q, eval_mul, eval_pow, eval_add]
        _ ≤ 2 ^ x.length := hcut x.length hx
    have hprod : 2 ^ b * p.eval s ≤ 2 ^ x.length := by nlinarith
    constructor
    · intro hlx
      have hy := hYes x hlx
      by_cases hle : b ≤ rFn x + 1
      · have h1 : 2 ^ b * 2 ^ (rFn x + 1 - b) ≤ 2 ^ b * est := by
          rw [← pow_add, Nat.add_sub_cancel' hle]
          exact hy.trans (Nat.mul_le_mul_right est (show p.eval s ≤ 2 ^ b by omega))
        exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos b)
      · rw [show rFn x + 1 - b = 0 by omega, pow_zero]
        have : 0 < 2 ^ (rFn x + 1) := Nat.two_pow_pos _
        by_contra h0; simp only [Nat.not_le, Nat.lt_one_iff] at h0
        have h0' : readNat (F.generate (G.generate x)) = 0 := h0
        rw [h0', Nat.mul_zero] at hy; omega
    · intro hge
      by_contra hnlx
      obtain ⟨a, hae, hax⟩ := hEx x hnlx
      have h1 : 2 ^ b * est ≤ 2 ^ x.length * a := by
        calc 2 ^ b * est ≤ 2 ^ b * (p.eval s * a) := Nat.mul_le_mul_left _ hae
          _ = (2 ^ b * p.eval s) * a := by ring
          _ ≤ 2 ^ x.length * a := Nat.mul_le_mul_right a hprod
      by_cases hle : b ≤ rFn x + 1
      · have h2 : 2 ^ (rFn x + 1) ≤ 2 ^ b * est := by
          rw [show rFn x + 1 = b + (rFn x + 1 - b) by omega, pow_add]
          exact Nat.mul_le_mul_left _ hge
        omega
      · have ha0 : a = 0 := by
          have : 2 ^ (rFn x + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          have : 2 ^ b ≤ 2 ^ x.length := by nlinarith
          by_contra hne; have : 1 ≤ a := Nat.pos_of_ne_zero hne; nlinarith
        rw [ha0, Nat.mul_zero, Nat.le_zero] at hae
        have hae' : est = 0 := hae
        rw [hae'] at hge
        exact Nat.not_lt.mpr hge (Nat.two_pow_pos _)

theorem g2_no_poly_approx (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ ∃ F : Generator, ApproximatesGlobalRank p F := by
  rintro ⟨F, hF⟩
  obtain ⟨L, hL, hnNP⟩ := Diagonal.np_strict.2
  obtain ⟨proto⟩ := hMIP L hL
  obtain ⟨G, hG⟩ := g2_exp_gap_of_mip proto
  have hGame : Writes (id : List Bool → List Bool) (fun x => encodeGame (proto.game x)) :=
    ⟨proto.compile, proto.compile_eq⟩
  obtain ⟨hr, _⟩ := Writes.splitUnary (n := fun x => (proto.game x).r)
    (w := fun x => unary (proto.game x).q₁ ++ (unary (proto.game x).q₂ ++ (unary (proto.game x).a₁ ++ (unary (proto.game x).a₂ ++
      frame (frameWords (List.ofFn fun j => encodeCircuit ((proto.game x).question₁ j)))
        (frame (frameWords (List.ofFn fun j => encodeCircuit ((proto.game x).question₂ j))) (encodeCircuit (proto.game x).accept))))))
    (hGame.eq fun x => by unfold encodeGame; simp only [List.append_assoc])
  apply hnNP
  refine no_poly_approx_of_exp_gap G (fun x => (proto.game x).r) hr p F ?_ ?_
  · intro x hlx
    obtain ⟨hEq, hY, _⟩ := hG x
    exact (hF (G.generate x) _ _ (hEq ▸ GlobalRankEncoding.readInstance_encode _) (hY hlx)).1
  · intro x hnlx
    obtain ⟨hEq, _, hN⟩ := hG x
    have hM := (proto.game x).optimalCount_spec
    have hrk := compileGame_rank (proto.game x) (2 ^ ((proto.game x).r + 1)) _ hM
    exact ⟨2 * (proto.game x).optimalCount,
      (hF (G.generate x) _ _ (hEq ▸ GlobalRankEncoding.readInstance_encode _) hrk).2,
      hN hnlx _ hrk.1⟩

theorem g2_no_short_np_certificates (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ HasShortPromiseCertificates (globalRankGap p) ∧
    ¬ HasShortPromiseCertificates (globalRankGap p).swap :=
  no_short_np_certs_of_nexp_hard fun _ hL => g2_poly_factor_gap hMIP p hL

theorem g2_no_nsubexp_separator (hMIP : FeigeLovaszMIP) (hSep : NExpNotNSubexp)
    (p : Polynomial Nat) :
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (globalRankGap p)) ∧
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (globalRankGap p).swap) :=
  no_nsubexp_sep_of_nexp_hard hSep fun _ hL => g2_poly_factor_gap hMIP p hL

end NPOracle.GameComplexity
