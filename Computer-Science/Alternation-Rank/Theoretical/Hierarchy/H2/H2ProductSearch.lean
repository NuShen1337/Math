import Theoretical.Hierarchy.H2.H2ShiftFilter
import Theoretical.LocalCert.LocalCertAMAM
import Theoretical.Semantic.SemanticGraphE3

/-! Direct products for the reference search problem. Each challenge
contains m + 2 independent rows. To amplify a search algorithm, repeat
the entire challenge with fresh coins and the same advice. -/

namespace NPOracle.H2Lowness.ParityFilter.Probe

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue LocalCert
open AdaptiveSATBlocks (readTable)

private theorem count_all {d k : Nat} (P : Transcript d → Prop) :
    eventCount (Transcript (k * d)) (fun x => ∀ i : Fin k, P (readTable x i)) =
      eventCount (Transcript d) P ^ k := by
  rw [← eventCount_equiv (tableEquiv k d)]
  simp only [readTable_tableEquiv]
  let e : {x : Fin k → Transcript d // ∀ i, P (x i)} ≃ (Fin k → {r // P r}) :=
    ⟨fun x i => ⟨x.val i, x.property i⟩, fun y => ⟨fun i => (y i).val, fun i => (y i).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [eventCount_card, Nat.card_congr e, Nat.card_fun, Nat.card_fin, ← eventCount_card]

private theorem card_rows (k d : Nat) :
    Fintype.card (Transcript (k * d)) = Fintype.card (Transcript d) ^ k := by
  rw [← Fintype.card_congr (tableEquiv k d), Fintype.card_fun, Fintype.card_fin]

/-- Requiring all m + 2 answers provides exponentially small soundness. -/
def direct (D : Probe) : Probe where
  coins m := (m + 2) * D.coins m
  proof m := (m + 2) * D.proof m
  test m t x y := decide (∀ i : Fin (m + 2),
    D.test m t (readTable x i) (readTable y i) = true)
  sizes := by
    intro A s m hm
    have hk := hm.add (Counts.constant _ 2)
    obtain ⟨hc, hp⟩ := D.sizes hm
    exact ⟨hk.mul hc, hk.mul hp⟩
  timed := by
    intro A s m t hm ht x y hx hy
    let k := fun a => m a + 2
    have hk := hm.add (Counts.constant _ 2)
    obtain ⟨hc, hp⟩ := D.sizes hm
    refine Tests.every hk (fun a i => D.test (m a) (t a) (readTable (x a) i) (readTable (y a) i)) ?_
    have col := Counts.column s k
    have u := Writes.subrow (hc.row k) (bits := fun z => x z.1) (hx.row k) (fun z => z.2) col
    have v := Writes.subrow (hp.row k) (bits := fun z => y z.1) (hy.row k) (fun z => z.2) col
    exact D.timed (hm.row k) (ht.row k) _ _ u v

variable {D : Probe} {m t : Nat}

theorem direct_accepts (x : Transcript ((m + 2) * D.coins m)) :
    D.direct.accepts m t x ↔ ∀ i : Fin (m + 2), D.accepts m t (readTable x i) := by
  simp only [accepts, direct, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy⟩ i
    exact ⟨_, hy i⟩
  · intro h
    choose f hf using h
    obtain ⟨y, e⟩ := table_onto_bits _ _ f
    exact ⟨y, by rw [e]; exact hf⟩

theorem direct_total (total : ∀ r, D.accepts m t r) :
    ∀ r, D.direct.accepts m t r :=
  fun r => (direct_accepts r).mpr fun _ => total _

theorem direct_sound (bad : D.low m t) :
    3 ^ (m + 2) * eventCount _ (D.direct.accepts m t) ≤
      Fintype.card (Transcript (D.direct.coins m)) := by
  have e : D.direct.accepts m t = fun x => ∀ i : Fin (m + 2),
      D.accepts m t (readTable (n := D.coins m) x i) :=
    funext fun x => propext (direct_accepts x)
  rw [e]
  change 3 ^ (m + 2) * eventCount (Transcript ((m + 2) * D.coins m))
    (fun x => ∀ i : Fin (m + 2), D.accepts m t (readTable x i)) ≤ _
  rw [count_all (D.accepts m t), ← mul_pow]
  exact (Nat.pow_le_pow_left bad (m + 2)).trans_eq (card_rows _ _).symm

private theorem first_order (b g k : Nat) :
    (b + k * g) * b ^ k ≤ b * (b + g) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (b + k * g) * b ^ k * (b + g) := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (k * g ^ 2 * b ^ k)]
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ ih

private theorem amplify_count {b g n k : Nat} (pos : 0 < n) (split : b + g = n) (h : 2 * n ≤ k * g) :
    3 * b ^ k ≤ n ^ k := by
  have hn := first_order b g k
  rw [split] at hn
  by_cases hb : b = 0
  · subst b
    by_cases hk : k = 0
    · subst k
      simp at h
      omega
    · simp [zero_pow hk]
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hb)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega : b * 3 ≤ b + k * g)).trans hn

private theorem union_count (b g k : Nat) :
    (b + g) ^ k * (b + g) ≤ b ^ k * (b + g) + k * g * (b + g) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_right b ih, Nat.zero_le (k * g ^ 2 * (b + g) ^ k)]

private theorem count_any {d k : Nat} (P : Transcript d → Prop) :
    eventCount (Transcript (k * d)) (fun x => ∃ i : Fin k, P (readTable x i)) *
      Fintype.card (Transcript d) ≤
      k * eventCount _ P * Fintype.card (Transcript (k * d)) := by
  have u := union_count (eventCount _ (fun r => ¬ P r)) (eventCount _ P) k
  rw [eventCount_compl] at u
  have h := eventCount_compl (fun x : Transcript (k * d) => ∃ i : Fin k, P (readTable x i))
  simp only [not_exists, card_rows] at h
  rw [count_all (fun r => ¬ P r)] at h
  rw [card_rows]
  exact Nat.le_of_add_le_add_left (a := eventCount _ (fun r => ¬ P r) ^ k * Fintype.card (Transcript d))
    (by rw [← add_mul, h]; exact u)

namespace Responder

variable (R : D.Responder) (P : Polynomial Nat)

/-- One advice word must work on a 1/P fraction of the product challenges. -/
def hits (m t : Nat) : Prop :=
  ∃ a, Fintype.card (Transcript (D.coins m)) ≤
    P.eval m * eventCount _ (fun r => R.run m t a r = true)

/-- Draw 2P independent challenges. The proof string is the original
advice word, shared by all rows. In particular the verifier has no
oracle for finding witnesses. -/
def trials (cut : Nat) : Probe where
  coins m := (2 * P.eval m) * D.coins m
  proof m := R.bits.eval m
  test m t x a := decide (cut ≤ m) && decide (∃ i : Fin (2 * P.eval m), R.run m t a (readTable x i) = true)
  sizes := by
    intro A s m hm
    exact ⟨((Counts.constant _ 2).mul (hm.eval P)).mul (D.sizes hm).1, hm.eval R.bits⟩
  timed := by
    intro A s m t hm ht x a hx ha
    let k := fun z => 2 * P.eval (m z)
    have hk := (Counts.constant s 2).mul (hm.eval P)
    apply ((Counts.constant _ cut).le hm).and
    refine Tests.some hk (fun z i => R.run (m z) (t z) (a z) (readTable (x z) i)) ?_
    have u := Writes.subrow ((D.sizes hm).1.row k) (bits := fun z => x z.1)
      (hx.row k) (fun z => z.2) (Counts.column s k)
    have v := R.timed (hm.row k) (ht.row k) (fun z => a z.1) _ (ha.row k) u
    exact D.timed (hm.row k) (ht.row k) _ _ u v

def repeatAdvice (cut : Nat) : (R.trials P cut).Responder where
  bits := R.bits
  reply _ _ a _ := a
  timed := by
    intro A s m t hm ht a x ha hx
    exact ha

theorem repeat_success {cut : Nat} (ge : cut ≤ m) (ok : R.hits P m t) : (R.repeatAdvice P cut).succeeds m t := by
  obtain ⟨a, ha⟩ := ok
  refine ⟨a, ?_⟩
  let n := D.coins m
  let k := 2 * P.eval m
  let f := fun r => R.run m t a r = true
  have sub : eventCount _ (fun r => (R.repeatAdvice P cut).run m t a r ≠ true) ≤
      eventCount (Transcript (k * n)) (fun r => ∀ i : Fin k, ¬ f (readTable r i)) := by
    refine eventCount_mono fun r fail i hi => fail ?_
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ge, decide_eq_true (show ∃ j : Fin k, f (readTable r j) from ⟨i, hi⟩)⟩
  refine (Nat.mul_le_mul_left _ sub).trans ?_
  rw [count_all (fun r => ¬ f r)]
  refine (amplify_count Fintype.card_pos (eventCount_compl f) ?_).trans_eq (card_rows k n).symm
  unfold k
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 ha

theorem trials_low {cut : Nat}
    (bad : 3 * (2 * P.eval m) * eventCount _ (D.accepts m t) ≤
      Fintype.card (Transcript (D.coins m))) : (R.trials P cut).low m t := by
  let n := Fintype.card (Transcript (D.coins m))
  let k := 2 * P.eval m
  let N := Fintype.card (Transcript (k * D.coins m))
  have sub : eventCount _ ((R.trials P cut).accepts m t) ≤
      eventCount (Transcript (k * D.coins m)) (fun x => ∃ i : Fin k, D.accepts m t (readTable x i)) := by
    refine eventCount_mono ?_
    rintro x ⟨a, ha⟩
    obtain ⟨i, hi⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp ha).2
    exact ⟨i, _, hi⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n from Fintype.card_pos)
  calc
    _ ≤ 3 * (k * eventCount _ (D.accepts m t) * N) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 3 ((Nat.mul_le_mul_right n sub).trans (count_any (D.accepts m t)))
    _ = 3 * k * eventCount _ (D.accepts m t) * N := by ring
    _ ≤ n * N := Nat.mul_le_mul_right _ bad
    _ = _ := Nat.mul_comm n N

theorem before_cut {cut : Nat} (lt : m < cut) : (R.trials P cut).low m t := by
  have empty : ∀ x, ¬ (R.trials P cut).accepts m t x := by
    rintro x ⟨a, ha⟩
    exact (Nat.not_le.mpr lt) (of_decide_eq_true ((Bool.and_eq_true _ _).mp ha).1)
  simp [low, eventCount, empty]

/-- Fixing the random seed preserves the average success rate, including
when a search algorithm samples correlated candidates for all rows. -/
theorem fix_seed {S : Type} [Fintype S] [Nonempty S] (seed : S → Transcript (R.bits.eval m)) :
    ∃ a, eventCount (S × Transcript (D.coins m))
          (fun p => R.run m t (seed p.1) p.2 = true) ≤
        Fintype.card S * eventCount _ (fun r => R.run m t a r = true) := by
  classical
  let wins := fun s => eventCount _ (fun r => R.run m t (seed s) r = true)
  obtain ⟨s, _, best⟩ := Finset.exists_max_image Finset.univ wins Finset.univ_nonempty
  refine ⟨seed s, ?_⟩
  rw [eventCount_pair]
  exact (Finset.sum_le_sum (s := Finset.univ) (f := wins) (g := fun _ => wins s)
    (fun i hi => best i hi)).trans_eq (by simp [wins])

theorem randomized_hits {S : Type} [Fintype S] [Nonempty S]
    (seed : S → Transcript (R.bits.eval m))
    (ok : Fintype.card (S × Transcript (D.coins m)) ≤
      P.eval m * eventCount _ (fun p : S × Transcript (D.coins m) =>
        R.run m t (seed p.1) p.2 = true)) : R.hits P m t := by
  obtain ⟨a, better⟩ := R.fix_seed (t := t) seed
  refine ⟨a, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := S))⟩
  rw [Fintype.card_prod] at ok
  rw [mul_left_comm]
  exact ok.trans (Nat.mul_le_mul_left _ better)

end Responder

/-- An unconditional baseline. A fixed answer can be selected as advice
with success at least the density of accepting tape/proof pairs. -/
theorem fixed_proof_search (D : Probe) :
    ∃ R : D.Responder, ∀ m t, ∃ a,
      eventCount (Transcript (D.proof m) × Transcript (D.coins m))
        (fun p => D.test m t p.2 p.1 = true) ≤
      Fintype.card (Transcript (D.proof m)) *
        eventCount _ (fun r => R.run m t a r = true) := by
  obtain ⟨p, hp⟩ := unary_bound (f := D.proof)
    (D.sizes (Writes.input (id : List Bool → List Bool)).length).2
  let R : D.Responder := {
    bits := p
    reply := fun m _ a _ => padCoinPrefix (hp m) a
    timed := by
      intro A s m t hm ht a r ha hr
      exact prefix_writer (D.sizes hm).2 (fun z => hp (m z)) a ha }
  refine ⟨R, ?_⟩
  intro m t
  choose f hf using (prefix_onto (hp m))
  obtain ⟨a, h⟩ := R.fix_seed (t := t) f
  refine ⟨a, ?_⟩
  simpa only [Responder.run, R, hf] using h

theorem total_search (D : Probe) :
    ∃ R : D.Responder, ∀ m t, (∀ r, D.accepts m t r) →
      ∃ a, Fintype.card (Transcript (D.coins m)) ≤ 2 ^ D.proof m *
        eventCount _ (fun r => R.run m t a r = true) := by
  obtain ⟨R, avg⟩ := D.fixed_proof_search
  refine ⟨R, ?_⟩
  intro m t ok
  obtain ⟨a, best⟩ := avg m t
  have card : Fintype.card (Transcript (D.proof m)) = 2 ^ D.proof m := by simp [Transcript]
  rw [card] at best
  refine ⟨a, le_trans ?_ best⟩
  rw [← eventCount_equiv (Equiv.prodComm _ _), eventCount_pair]
  calc
    _ = ∑ _r : Transcript (D.coins m), (1 : Nat) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun r _ => ?_
      obtain ⟨y, hy⟩ := ok r
      rw [eventCount_card]
      apply Nat.card_pos_iff.mpr
      exact ⟨⟨⟨y, hy⟩⟩, inferInstance⟩

/-- The density bound cannot be improved for fixed replies. Copying
the tape solves this example everywhere once input-dependent replies
are allowed. -/
theorem fixed_proof_tight (p : Nat) :
    ∃ test : Transcript p → Transcript p → Bool,
      (∀ r, test r r = true) ∧
      (∀ y, eventCount _ (fun r => test r y = true) = 1) ∧
      Fintype.card (Transcript p) = 2 ^ p := by
  refine ⟨fun r y => decide (r = y), fun _ => by simp, ?_, by simp [Transcript]⟩
  intro y
  simp only [eventCount, decide_eq_true_eq]
  refine Eq.trans (congrArg Finset.card ?_) (Finset.card_singleton y)
  ext r
  simp

theorem direct_filter (D : Probe) (R : D.direct.Responder) (P : Polynomial Nat) :
    ∃ cut : Nat, ∀ k ≥ cut, ∀ base : Nat → Nat,
      ∃ pick, InSigmaTwo (language pick) ∧
        (∀ m, m < k → pick m (base m)) ∧
        (∀ m t, k ≤ m → R.hits P m t → pick m t) ∧
        (∀ m t, pick m t → t = base m ∨ ¬ D.low m t) := by
  obtain ⟨cut, enough⟩ := SemanticGraph.poly_lt_two_pow (C 3 * (C 2 * P))
  refine ⟨cut, ?_⟩
  intro k hk base
  let A := R.repeatAdvice P k
  refine ⟨_, A.uniform_initial base k, fun _ lt => .inl ⟨lt, rfl⟩,
    fun _ _ ge ok => .inr (A.keep (R.repeat_success P ge ok)), ?_⟩
  rintro m t (⟨_, same⟩ | pass)
  · exact .inl same
  right
  intro bad
  apply A.reject _ pass
  by_cases ge : cut ≤ m
  · apply R.trials_low
    have le : 3 * (2 * P.eval m) ≤ 3 ^ (m + 2) := by
      have lt := enough m ge
      simp only [eval_mul, eval_C] at lt
      exact (show 3 * (2 * P.eval m) ≤ 2 ^ (m + 2) by omega).trans
        (Nat.pow_le_pow_left (by decide) _)
    exact (Nat.mul_le_mul_right _ le).trans (direct_sound bad)
  · exact R.before_cut P (by omega)

end NPOracle.H2Lowness.ParityFilter.Probe

namespace NPOracle.H2Closure

open BitOracleCount TodaExistential.Timed H2Lowness H2Lowness.ParityFilter

/-- The product challenge is fixed before the algorithm or the inverse
success bound is chosen. The same filter works for every target PH language. -/
theorem parity_product_search (h : InBPPNPBatch parityLanguage) :
    ∃ (tags : Polynomial Nat) (full : Nat → Nat → Prop) (base : Nat → Nat) (D : Probe),
      (∀ m, base m < tags.eval m ∧ full m (base m) ∧ ∀ r, D.direct.accepts m (base m) r) ∧
      (∃ R : D.direct.Responder, ∀ m, ∃ a,
        Fintype.card (Transcript (D.direct.coins m)) ≤ 2 ^ D.direct.proof m *
          eventCount _ (fun r => R.run m (base m) a r = true)) ∧
      (∀ R : D.direct.Responder, ∀ P : Polynomial Nat, ∀ n : Nat,
        (∀ m, n ≤ m → R.hits P m (base m)) →
        (∃ pick, InSigmaTwo (language pick) ∧ (∀ m t, pick m t → full m t) ∧
          (∀ m, pick m (base m)) ∧ ∀ L, InPH L → Uses tags pick L) ∧ H2Collapse) := by
  obtain ⟨B, full, base, D, high, low, _, keep, _, core⟩ := parity_sampling_window h
  refine ⟨B, full, base, D.totalize, fun m => ⟨(keep m).1, (keep m).2,
    Probe.direct_total (D.totalize_complete (high m))⟩, ?_, ?_⟩
  · obtain ⟨R, works⟩ := D.totalize.direct.total_search
    exact ⟨R, fun m => works m (base m) (Probe.direct_total (D.totalize_complete (high m)))⟩
  intro R P n ok
  obtain ⟨cut, filt⟩ := D.totalize.direct_filter R P
  obtain ⟨pick, hs, early, late, safe⟩ := filt (max cut n) (le_max_left _ _) base
  have valid (m t : Nat) (pass : pick m t) : full m t := by
    rcases safe m t pass with rfl | yes
    · exact (keep m).2
    · by_contra nf
      exact yes (D.totalize_low (low m t nf))
  have all (m : Nat) : pick m (base m) := by
    rcases lt_or_ge m (max cut n) with lt | ge
    · exact early m lt
    · exact late m _ ge (ok m ((le_max_right _ _).trans ge))
  have use (L) (hl : InPH L) : Uses B pick L :=
    (core L hl).1 pick valid (fun m => ⟨⟨_, (keep m).1⟩, le_rfl, all m⟩)
  exact ⟨⟨pick, hs, valid, all, use⟩, h2_collapse_of_lower h fun L hl => discharge (use L hl) hs⟩

/-- If H2 fails, each polynomial-time responder with polynomial advice
misses every inverse polynomial success target at arbitrarily large lengths. -/
theorem parity_product_obstruction (h : InBPPNPBatch parityLanguage) (fail : ¬ H2Collapse) :
    ∃ (tags : Polynomial Nat) (base : Nat → Nat) (D : Probe),
      (∀ m, base m < tags.eval m ∧ ∀ r, D.direct.accepts m (base m) r) ∧
      ∀ R : D.direct.Responder, ∀ P : Polynomial Nat, ∀ n,
        ∃ m, n ≤ m ∧ ¬ R.hits P m (base m) := by
  obtain ⟨B, _, base, D, total, _, solve⟩ := parity_product_search h
  refine ⟨B, base, D, fun m => ⟨(total m).1, (total m).2.2⟩, ?_⟩
  intro R P n
  by_contra! ok
  exact fail (solve R P n ok).2

end NPOracle.H2Closure
