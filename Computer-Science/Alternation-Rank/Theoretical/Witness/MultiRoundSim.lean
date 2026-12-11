import Theoretical.Witness.MultiRoundSimTM
import Theoretical.Witness.MultiRoundSimBinary
import Theoretical.Witness.WitnessBreakpointClock
import Theoretical.Witness.WitnessBreakpointCount
import Paper.RotationBudget
import Theoretical.Witness.RandomCutSampling
import Theoretical.Witness.RandomCutClock
import Paper.RandomizedMonotone
import Paper.MonotoneBatches

namespace NPOracle.MultiRoundSim

open BitEmit ProjectionBucket SATQueryCertificate TodaExistential.Timed
  WitnessBreakpoint RandomCutSampling FairSampling

theorem rotPeriod_pos (a K : Nat) : 0 < rotPeriod a K := by
  unfold rotPeriod
  split <;> [omega; split <;> omega]

theorem rotK_le (a r m : Nat) : rotK a r m ≤ a := min_le_left _ _

theorem rotK_eq_capped (a r m : Nat) : rotK a r m = cappedCapacity (a + 1) r m - 1 := by
  rw [rotK, cappedCapacity_eq]
  have hp := balancedCapacity_pos r m
  omega

theorem rotAt_count_le (a K : Nat) (hK : K ≤ a) (u : Fin (rotPeriod a K)) :
    (rotAt a K hK u).count ≤ K := by
  have hb := (rotAt a K hK u).budget
  have hc := (rotAt a K hK u).count_le
  by_cases ha : a = 0
  · change (rotAt a K hK u).count ≤ K; change _ ≤ a at hc; omega
  · by_cases he : (a - K) % 2 = 0
    · have hm : (rotAt a K hK u).m = (rotAt a K hK u).a := by
        simp [rotAt, rotPeriod, ha, he]
      have hd : (rotAt a K hK u).d = a - K := by simp [rotAt, rotSpan, he]
      have := hb.1 hm
      change _ = a - (rotAt a K hK u).d at this
      omega
    · have hm : (rotAt a K hK u).m = (rotAt a K hK u).a + 1 := by
        simp [rotAt, rotPeriod, ha, he]
      have hd : (rotAt a K hK u).d = a - K + 1 := by simp [rotAt, rotSpan, he]
      have := hb.2 hm
      change _ ≤ a + 1 - (rotAt a K hK u).d at this
      omega

theorem rotBits_fit (a K : Nat) :
    rotPeriod a K ≤ 2 ^ rotBits a K ∧ 2 * (2 ^ rotBits a K - rotPeriod a K) ≤ 2 ^ rotBits a K := by
  have hpos := rotPeriod_pos a K
  have hle : rotPeriod a K ≤ 2 ^ rotBits a K := Nat.le_pow_clog (by decide) _
  refine ⟨hle, ?_⟩
  cases hb : rotBits a K with
  | zero => rw [hb, pow_zero] at hle; omega
  | succ b =>
    have hlt : b < Nat.clog 2 (rotPeriod a K) := by rw [← rotBits, hb]; omega
    have hgt : 2 ^ b < rotPeriod a K := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
    rw [pow_succ]
    omega

section SplitLemmas

theorem splitOffset_zero (len k : Nat) : splitOffset len k 0 = 0 := by simp [splitOffset]

theorem splitOffset_last (len k : Nat) : splitOffset len k (k + 1) = len := by
  have hlt : len % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
  have hdm : (k + 1) * (len / (k + 1)) + len % (k + 1) = len := Nat.div_add_mod _ _
  simp only [splitOffset, min_eq_right hlt.le, hdm]

theorem splitOffset_succ (len k j : Nat) :
    splitOffset len k (j + 1) =
      splitOffset len k j + (len / (k + 1) + if j < len % (k + 1) then 1 else 0) := by
  simp only [splitOffset, Nat.add_mul, Nat.one_mul]
  split <;> omega

theorem splitOffset_mono (len k : Nat) {i j : Nat} (h : i ≤ j) :
    splitOffset len k i ≤ splitOffset len k j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases he : i = j + 1
    · subst he; exact le_rfl
    · rw [splitOffset_succ]; exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem splitOffset_le (len k j : Nat) (h : j ≤ k + 1) : splitOffset len k j ≤ len :=
  (splitOffset_mono len k h).trans_eq (splitOffset_last len k)

theorem chunkLen_eq (len k j : Nat) :
    chunkLen len k j = len / (k + 1) + if j < len % (k + 1) then 1 else 0 := by
  unfold chunkLen; rw [splitOffset_succ, Nat.add_sub_cancel_left]

theorem activeCount_le (len k : Nat) : activeCount len k ≤ k := by
  unfold activeCount; split <;> [exact min_le_left _ _; omega]

theorem chunkLen_pos_active {len k j : Nat} (hlen : 0 < len) (hj : j ≤ activeCount len k) :
    0 < chunkLen len k j := by
  rw [chunkLen_eq]
  simp only [activeCount, hlen, ↓reduceIte] at hj
  by_cases h : len ≤ k
  · have hq : len / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hr : len % (k + 1) = len := Nat.mod_eq_of_lt (by omega)
    have : j < len := by omega
    simp [hq, hr, this]
  · have hq : 0 < len / (k + 1) := Nat.div_pos (by omega) (Nat.succ_pos k)
    omega

theorem splitOffset_active_end {len k : Nat} (hlen : 0 < len) :
    splitOffset len k (activeCount len k + 1) = len := by
  simp only [activeCount, hlen, ↓reduceIte]
  by_cases h : len ≤ k
  · rw [min_eq_right (by omega), Nat.sub_add_cancel hlen]
    unfold splitOffset
    rw [Nat.div_eq_of_lt (show len < k + 1 by omega), Nat.mod_eq_of_lt (show len < k + 1 by omega)]
    simp
  · rw [min_eq_left (by omega)]
    exact splitOffset_last len k

theorem splitOffset_active_bounds {len k j : Nat} (hj : j < activeCount len k) :
    1 ≤ splitOffset len k (j + 1) ∧ splitOffset len k (j + 1) < len := by
  have hlen : 0 < len := by
    unfold activeCount at hj; split at hj <;> omega
  have h1 : 1 ≤ splitOffset len k 1 := by
    have := chunkLen_pos_active (k := k) hlen (Nat.zero_le _)
    rw [chunkLen, splitOffset_zero, Nat.sub_zero] at this
    exact this
  have h2 := splitOffset_mono len k (show 1 ≤ j + 1 by omega)
  have h3 := splitOffset_mono len k (show j + 2 ≤ activeCount len k + 1 by omega)
  have h4 := splitOffset_active_end (k := k) hlen
  have h5 : 0 < chunkLen len k (j + 1) := chunkLen_pos_active hlen hj
  rw [chunkLen] at h5
  exact ⟨h1.trans h2, by
    have hlt : splitOffset len k (j + 1) < splitOffset len k (j + 2) := Nat.lt_of_sub_pos h5
    exact hlt.trans_le (h3.trans_eq h4)⟩

theorem chunkLen_le_cap {r m len j : Nat} (hle : len ≤ balancedCapacity (r + 1) m) :
    chunkLen len (batchSize (r + 1) m) j ≤ balancedCapacity r (m - batchSize (r + 1) m) := by
  have hcap : len ≤ (batchSize (r + 1) m + 1) * balancedCapacity r (m - batchSize (r + 1) m) :=
    hle.trans_eq (balancedCapacity_step r m).2
  generalize batchSize (r + 1) m = k at hcap ⊢
  generalize balancedCapacity r (m - k) = C at hcap ⊢
  have hdm : (k + 1) * (len / (k + 1)) + len % (k + 1) = len := Nat.div_add_mod _ _
  have hq : len / (k + 1) ≤ C := Nat.div_le_of_le_mul hcap
  rw [chunkLen_eq]
  by_cases he : len / (k + 1) = C
  · rw [he] at hdm
    have hr : len % (k + 1) = 0 := by omega
    simp [he, hr]
  · split <;> omega

private theorem count_true_antitone {k : Nat} {f : Fin k → Bool}
    (hanti : ∀ i j : Fin k, i ≤ j → f j = true → f i = true) :
    let yes := (List.ofFn f).count true
    (∀ i : Fin k, i.val < yes → f i = true) ∧ (∀ i : Fin k, yes ≤ i.val → f i = false) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases h0 : f 0 with
    | false =>
      have hall (i : Fin (k + 1)) : f i = false := by
        cases hi : f i
        · rfl
        · have := hanti 0 i (Fin.zero_le i) hi; rw [h0] at this; cases this
      have hcnt : (List.ofFn f).count true = 0 := by
        rw [List.count_eq_zero, List.mem_ofFn]
        rintro ⟨i, hi⟩; rw [hall i] at hi; cases hi
      exact ⟨fun i hi => by rw [hcnt] at hi; omega, fun i _ => hall i⟩
    | true =>
      obtain ⟨h1, h2⟩ := ih (f := fun i : Fin k => f i.succ)
        (fun i j hij hj => hanti i.succ j.succ (Nat.succ_le_succ hij) hj)
      have hcnt : (List.ofFn f).count true = (List.ofFn (fun i : Fin k => f i.succ)).count true + 1 := by
        rw [List.ofFn_succ, List.count_cons, h0]; simp
      dsimp only
      rw [hcnt]
      constructor
      · intro i hi
        refine Fin.cases (fun _ => h0) (fun j hj => h1 j (by simpa using hj)) i hi
      · intro i hi
        refine Fin.cases (fun h => by simp at h) (fun j hj => h2 j (by simpa using hj)) i hi

end SplitLemmas

section BreakpointProtocol

variable {A : Type} (rounds calls : A → Nat) (rot : A → Rotation)
  (query : A → Nat → List Bool) (offset : A → Bool)

theorem breakpointProtocol_batches_length (O : List Bool → Bool) (a : A) :
    ((breakpointProtocol rounds calls rot query offset).batches O a).length = rounds a := by
  simp [Protocol.batches, breakpointProtocol]

theorem breakpointProtocol_invariant (O : List Bool → Bool) (a : A) (i : Nat) (hi : i ≤ rounds a) :
    let st := (breakpointProtocol rounds calls rot query offset).run O a i
    1 ≤ st.len ∧ st.lo + st.len ≤ (rot a).count + 1 ∧
      st.remR = rounds a - i ∧ st.remM ≤ calls a := by
  induction i with
  | zero =>
    simp [Protocol.run, breakpointProtocol]
  | succ i ih =>
    obtain ⟨hl, hb, hr, hm⟩ := ih (Nat.le_of_lt hi)
    let st := (breakpointProtocol rounds calls rot query offset).run O a i
    let k := batchSize st.remR st.remM
    let rep := ((breakpointProtocol rounds calls rot query offset).batch a st).map O
    let yes := rep.count true
    have hyes : yes ≤ activeCount st.len k := by
      have h1 : rep.count true ≤ rep.length := List.count_le_length
      have h2 : rep.length = activeCount st.len k := by simp [rep, breakpointProtocol, k]
      exact h1.trans_eq h2
    have hyk : yes ≤ k := hyes.trans (activeCount_le _ _)
    have hpos : 0 < chunkLen st.len k yes := chunkLen_pos_active hl hyes
    have hmono := splitOffset_mono st.len k (show yes ≤ yes + 1 by omega)
    have hle := splitOffset_le st.len k (yes + 1) (by omega)
    have hsum : st.lo + splitOffset st.len k yes + chunkLen st.len k yes ≤ st.lo + st.len := by
      unfold chunkLen; omega
    have hr' : st.remR = rounds a - i := hr
    have hm' : st.remM ≤ calls a := hm
    exact ⟨hpos, hsum.trans hb, by change st.remR - 1 = _; omega, by change st.remM - k ≤ _; omega⟩

theorem breakpointProtocol_query_budget (O : List Bool → Bool) (a : A) :
    (breakpointProtocol rounds calls rot query offset).totalQueries O a ≤ calls a := by
  suffices ∀ i, i ≤ rounds a →
      ((List.range i).map (fun j =>
        ((breakpointProtocol rounds calls rot query offset).roundBatch O a j).length)).sum +
      ((breakpointProtocol rounds calls rot query offset).run O a i).remM ≤ calls a by
    have := this (rounds a) le_rfl
    unfold Protocol.totalQueries Protocol.batches
    rw [List.map_map]
    exact Nat.le_of_add_right_le this
  intro i hi
  induction i with
  | zero => simp [Protocol.run, breakpointProtocol]
  | succ i ih =>
    have hilt : i < rounds a := hi
    have hprev := ih hilt.le
    obtain ⟨_, _, hr, _⟩ := breakpointProtocol_invariant rounds calls rot query offset O a i hilt.le
    let st := (breakpointProtocol rounds calls rot query offset).run O a i
    let k := batchSize st.remR st.remM
    have hrpos : 0 < st.remR := by dsimp [st]; omega
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    have hkm : k ≤ st.remM := by simpa [k, hr'] using (balancedCapacity_step r' st.remM).1
    have hblen : ((breakpointProtocol rounds calls rot query offset).roundBatch O a i).length =
        activeCount st.len k := by
      simp [Protocol.roundBatch, breakpointProtocol, st, k]
    have hale : activeCount st.len k ≤ k := activeCount_le _ _
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      hblen]
    change _ + _ + (st.remM - k) ≤ calls a
    change _ + st.remM ≤ calls a at hprev
    omega

theorem breakpointProtocol_queries_mem (O : List Bool → Bool) (a : A) {w : List Bool}
    (hw : w ∈ ((breakpointProtocol rounds calls rot query offset).batches O a).flatten) :
    ∃ j < (rot a).count, w = query a ((rot a).pick j) ∧
      1 ≤ (rot a).pick j ∧ (rot a).pick j ≤ (rot a).a := by
  let P := breakpointProtocol rounds calls rot query offset
  simp only [Protocol.batches, List.mem_flatten, List.mem_map, List.mem_range] at hw
  obtain ⟨bs, ⟨i, hi, rfl⟩, hwb⟩ := hw
  change i < rounds a at hi
  obtain ⟨_, hb, _, _⟩ := breakpointProtocol_invariant rounds calls rot query offset O a i (Nat.le_of_lt hi)
  have hwb' : w ∈ P.batch a (P.run O a i) := hwb
  change (P.run O a i).lo + (P.run O a i).len ≤ (rot a).count + 1 at hb
  generalize P.run O a i = st at hb hwb'
  simp only [P, breakpointProtocol, List.mem_ofFn] at hwb'
  obtain ⟨j, rfl⟩ := hwb'
  obtain ⟨hlo, hhi⟩ := splitOffset_active_bounds j.isLt
  have hidx : st.lo + splitOffset st.len (batchSize st.remR st.remM) (j.val + 1) - 1 < (rot a).count := by omega
  have hchg := ((rot a).pick_iff _).mpr ⟨_, hidx, rfl⟩
  exact ⟨_, hidx, rfl, hchg.1, hchg.2.1⟩

private def breakTarget (r : Rotation) (v : Nat) : Nat :=
  (Finset.univ.filter fun j : Fin r.count => r.pick j.val ≤ v).card

private theorem breakTarget_le (r : Rotation) (v : Nat) : breakTarget r v ≤ r.count :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin r.count)

private theorem breakTarget_ge_iff (r : Rotation) (v c : Nat) (hc1 : 1 ≤ c) (hc2 : c ≤ r.count) :
    c ≤ breakTarget r v ↔ r.pick (c - 1) ≤ v := by
  let S := Finset.univ.filter fun j : Fin r.count => r.pick j.val ≤ v
  constructor
  · intro h
    by_contra! hlt
    have hsub : S ⊆ Finset.univ.filter fun j : Fin r.count => j.val < c - 1 := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra! hge
      rcases hge.eq_or_lt with he | hlt'
      · rw [he] at hlt; omega
      · exact absurd (r.pick_strict hlt') (by omega)
    have hcard : (Finset.univ.filter fun j : Fin r.count => j.val < c - 1).card = c - 1 := by
      let f : Fin (c - 1) → Fin r.count := fun j => ⟨j.val, by omega⟩
      have heq : (Finset.univ.filter fun j : Fin r.count => j.val < c - 1) =
          Finset.univ.image f := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨t, ht⟩ => by
          have : t.val = j.val := congrArg Fin.val ht; omega⟩
      have hf_inj : Function.Injective f := fun x y hxy =>
        Fin.ext (by simpa [f] using hxy)
      rw [heq, Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]
    have := (Finset.card_le_card hsub).trans_eq hcard
    change S.card ≤ c - 1 at this
    change c ≤ S.card at h
    omega
  · intro h
    let f : Fin c → Fin r.count := fun j => ⟨j.val, by omega⟩
    have hsub : Finset.univ.image f ⊆ S := by
      intro j hj
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f]
      rcases (show t.val ≤ c - 1 by omega).eq_or_lt with he | hlt
      · rwa [he]
      · exact (r.pick_strict hlt).le.trans h
    have hf_inj : Function.Injective f := fun x y hxy =>
      Fin.ext (by simpa [f] using hxy)
    have hcard : (Finset.univ.image f).card = c := by
      rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]
    exact hcard.symm.trans_le (Finset.card_le_card hsub)

private theorem breakTarget_eq_prefixChanges (r : Rotation) (v : Nat) (hv : v ≤ r.a) :
    breakTarget r v = prefixChanges r.prediction v := by
  induction v with
  | zero =>
    rw [prefixChanges_zero, breakTarget, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h0
    have := ((r.pick_iff _).mpr ⟨j.val, j.isLt, rfl⟩).1
    omega
  | succ v ih =>
    rw [prefixChanges_succ, ← ih (by omega)]
    let S0 := Finset.univ.filter fun j : Fin r.count => r.pick j.val ≤ v
    let S1 := Finset.univ.filter fun j : Fin r.count => r.pick j.val ≤ v + 1
    by_cases he : r.prediction v = r.prediction (v + 1)
    · rw [ite_eq_left he, Nat.add_zero]
      change S1.card = S0.card
      congr 1; ext j
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_contra! hgt
        have hpe : r.pick j.val = v + 1 := by omega
        have hchg := (r.pick_iff (v + 1)).mpr ⟨j.val, j.isLt, hpe⟩
        exact hchg.2.2 he
      · omega
    · rw [ite_eq_right he]
      have hchg : r.changeAt (v + 1) := ⟨by omega, hv, he⟩
      obtain ⟨j, hj, hpe⟩ := (r.pick_iff (v + 1)).mp hchg
      let jf : Fin r.count := ⟨j, hj⟩
      have hins : S1 = insert jf S0 := by
        ext t
        simp only [S0, S1, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, jf]
        constructor
        · intro ht
          by_cases hte : r.pick t.val = v + 1
          · left; apply Fin.ext
            rcases lt_trichotomy t.val j with h | h | h
            · exact ((r.pick_strict h).ne (hte.trans hpe.symm)).elim
            · exact h
            · exact ((r.pick_strict h).ne (hpe.trans hte.symm)).elim
          · right; omega
        · rintro (rfl | ht)
          · simp [hpe]
          · omega
      have hnot : jf ∉ S0 := by
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, jf, hpe]; omega
      change S1.card = S0.card + 1
      rw [hins, Finset.card_insert_of_notMem hnot]

theorem breakpointProtocol_eval (O : List Bool → Bool) (a : A) {v : Nat}
    (hv : v ≤ (rot a).a)
    (hcap : (rot a).count + 1 ≤ balancedCapacity (rounds a) (calls a))
    (hO : ∀ k, 1 ≤ k → k ≤ (rot a).a → O (query a k) = decide (k ≤ v)) :
    (breakpointProtocol rounds calls rot query offset).eval O a =
      Bool.xor (offset a) ((rot a).prediction v) := by
  let P := breakpointProtocol rounds calls rot query offset
  let tgt := breakTarget (rot a) v
  have htgt_le : tgt ≤ (rot a).count := breakTarget_le (rot a) v
  suffices ∀ i, i ≤ rounds a →
      let st := P.run O a i
      st.lo ≤ tgt ∧ tgt < st.lo + st.len ∧ st.len ≤ balancedCapacity st.remR st.remM by
    obtain ⟨hlo, hhi, hlen⟩ := this (rounds a) le_rfl
    obtain ⟨_, _, hr, _⟩ := breakpointProtocol_invariant rounds calls rot query offset O a (rounds a) le_rfl
    have hr0 : (P.run O a (rounds a)).remR = 0 := by simpa [P] using hr
    have hlen1 : (P.run O a (rounds a)).len ≤ 1 := by
      simpa [hr0, balancedCapacity] using hlen
    have heq : (P.run O a (rounds a)).lo = tgt := by omega
    unfold Protocol.eval
    change Bool.xor (offset a) (Bool.xor ((rot a).prediction 0) ((P.run O a (rounds a)).lo % 2 == 1)) = _
    rw [heq, show tgt = prefixChanges (rot a).prediction v from
      breakTarget_eq_prefixChanges (rot a) v hv, ← output_from_prefixChanges]
  intro i hi
  induction i with
  | zero =>
    change 0 ≤ tgt ∧ tgt < 0 + ((rot a).count + 1) ∧ (rot a).count + 1 ≤ balancedCapacity (rounds a) (calls a)
    exact ⟨Nat.zero_le _, by omega, hcap⟩
  | succ i ih =>
    have hilt : i < rounds a := hi
    obtain ⟨hlo, hhi, hlen⟩ := ih hilt.le
    obtain ⟨hlpos, htop, hr, _⟩ := breakpointProtocol_invariant rounds calls rot query offset O a i hilt.le
    change 1 ≤ (P.run O a i).len at hlpos
    change (P.run O a i).lo + (P.run O a i).len ≤ (rot a).count + 1 at htop
    change (P.run O a i).remR = rounds a - i at hr
    dsimp only
    rw [Protocol.run]
    generalize P.run O a i = st at hlo hhi hlen hlpos htop hr ⊢
    let k := batchSize st.remR st.remM
    let f : Fin (activeCount st.len k) → Bool := fun j =>
      O (query a ((rot a).pick (st.lo + splitOffset st.len k (j.val + 1) - 1)))
    have hf (j : Fin (activeCount st.len k)) :
        f j = decide (st.lo + splitOffset st.len k (j.val + 1) ≤ tgt) := by
      obtain ⟨h1, h2⟩ := splitOffset_active_bounds j.isLt
      have hc1 : 1 ≤ st.lo + splitOffset st.len k (j.val + 1) := by omega
      have hc2 : st.lo + splitOffset st.len k (j.val + 1) ≤ (rot a).count := by omega
      have hchg := ((rot a).pick_iff _).mpr ⟨st.lo + splitOffset st.len k (j.val + 1) - 1,
        by omega, rfl⟩
      exact (hO _ hchg.1 hchg.2.1).trans
        (decide_eq_decide.mpr (breakTarget_ge_iff (rot a) v _ hc1 hc2).symm)
    have hanti : ∀ j₁ j₂ : Fin (activeCount st.len k), j₁ ≤ j₂ → f j₂ = true → f j₁ = true := by
      intro j₁ j₂ hle2 hj2
      rw [hf] at hj2 ⊢
      simp only [decide_eq_true_eq] at hj2 ⊢
      have hm := splitOffset_mono st.len k (show j₁.val + 1 ≤ j₂.val + 1 by omega)
      omega
    obtain ⟨hy1, hy2⟩ := count_true_antitone hanti
    have hrep : (P.batch a st).map O = List.ofFn f := by
      simp [P, breakpointProtocol, List.map_ofFn, f, k, Function.comp_def]
    let yes := ((P.batch a st).map O).count true
    have hyes_eq : yes = (List.ofFn f).count true := by simp [yes, hrep]
    have hyes_le : yes ≤ activeCount st.len k := by
      rw [hyes_eq]; exact (List.count_le_length).trans_eq List.length_ofFn
    have hmono := splitOffset_mono st.len k (show yes ≤ yes + 1 by omega)
    have hrpos : 0 < st.remR := by omega
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    have hlo' : st.lo + splitOffset st.len k yes ≤ tgt := by
      cases hy : yes with
      | zero => rwa [splitOffset_zero, Nat.add_zero]
      | succ y =>
        have hy' := hy1 ⟨y, by omega⟩ (by dsimp only; omega)
        rw [hf] at hy'
        simpa using hy'
    have hhi' : tgt < st.lo + splitOffset st.len k yes + chunkLen st.len k yes := by
      have hsum : st.lo + splitOffset st.len k yes + chunkLen st.len k yes =
          st.lo + splitOffset st.len k (yes + 1) := by unfold chunkLen; omega
      rw [hsum]
      by_cases hlt : yes < activeCount st.len k
      · have hn := hy2 ⟨yes, hlt⟩ (by rw [← hyes_eq])
        rw [hf] at hn
        simp only [decide_eq_false_iff_not] at hn
        omega
      · have he : yes = activeCount st.len k := by omega
        rwa [he, splitOffset_active_end hlpos]
    have hcap' : chunkLen st.len k yes ≤ balancedCapacity (st.remR - 1) (st.remM - k) := by
      dsimp only [k]
      have hlen' : st.len ≤ balancedCapacity (r' + 1) st.remM := by
        simpa [hr', Nat.succ_eq_add_one] using hlen
      rw [hr', Nat.succ_sub_one]
      exact chunkLen_le_cap hlen'
    exact ⟨hlo', hhi', hcap'⟩

private def countTrue_list (bs : List Bool) : Nat := bs.count true

private theorem countTrue_counts {X : Type} {t f : X → List Bool} (hf : Writes t f) :
    Counts t (fun x => (f x).count true) := by
  let k := fun x => (f x).length
  have hk := hf.length
  refine (Counts.filter hk (fun x i => (f x)[i.val]?.getD false)
    ((hf.row k).bit (Counts.column t k))).same fun x => ?_
  have aux : ∀ l : List Bool,
      (∑ i : Fin l.length, if l[i.val]?.getD false = true then 1 else 0) = l.count true := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem?_cons_zero,
        Option.getD_some, Fin.val_succ, List.getElem?_cons_succ, ih, List.count_cons]
      cases b <;> simp [Nat.add_comm]
  exact aux (f x)

private theorem unpackState {X : Type} {t : X → List Bool} {n : X → Nat} {st : X → SearchState}
    (h : Writes t (fun x =>
      frame (lowBits (n x) (st x).lo)
        (frame (lowBits (n x) (st x).len)
          (frame (List.replicate (st x).remR true) (List.replicate (st x).remM true))))) :
    Writes t (fun x => lowBits (n x) (st x).lo) ∧
    Writes t (fun x => lowBits (n x) (st x).len) ∧
    Counts t (fun x => (st x).remR) ∧
    Counts t (fun x => (st x).remM) := by
  obtain ⟨hlo, r1⟩ := read_frame
    (w := fun x => lowBits (n x) (st x).lo)
    (r := fun x => frame (lowBits (n x) (st x).len)
      (frame (List.replicate (st x).remR true) (List.replicate (st x).remM true))) h
  obtain ⟨hlen, r2⟩ := read_frame
    (w := fun x => lowBits (n x) (st x).len)
    (r := fun x => frame (List.replicate (st x).remR true) (List.replicate (st x).remM true)) r1
  obtain ⟨hr, hm⟩ := read_frame
    (w := fun x => List.replicate (st x).remR true)
    (r := fun x => List.replicate (st x).remM true) r2
  exact ⟨hlo, hlen, hr, hm⟩

/-- The shared balanced breakpoint-interval search protocol is uniformly clocked
whenever the width, budgets, rotation parameters, query encoder, and offset are clocked. -/
theorem breakpointProtocol_clocked {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) (hr : Counts s rounds) (hm : Counts s calls)
    (hrotA : Writes s (fun a => lowBits (n a) (rot a).a))
    (hrotM : Writes s (fun a => lowBits (n a) (rot a).m))
    (hrotU : Writes s (fun a => lowBits (n a) (rot a).u))
    (hrotD : Writes s (fun a => lowBits (n a) (rot a).d))
    (fit : ∀ a, 2 * ((rot a).a + 1) < 2 ^ n a)
    (hq : Writes
      (fun z : { p : A × Nat // 1 ≤ p.2 ∧ p.2 ≤ (rot p.1).a } =>
        frame (s z.val.1) (lowBits (n z.val.1) z.val.2))
      (fun z => query z.val.1 z.val.2))
    (hoff : Tests s offset) :
    (breakpointProtocol rounds calls rot query offset).Clocked s := by
  let P := breakpointProtocol rounds calls rot query offset
  let enc (a : A) (st : SearchState) : List Bool :=
    frame (lowBits (n a) st.lo)
      (frame (lowBits (n a) st.len)
        (frame (List.replicate st.remR true) (List.replicate st.remM true)))
  let cap (a : A) : Nat := 4 * n a + 3 + 2 * rounds a + calls a
  have fa1 (a : A) : (rot a).a + 1 < 2 ^ n a := by have := fit a; omega
  have hcnt_pred := breakpoint_clock hn rot hrotA hrotM hrotU hrotD fit (fun _ => 0)
    (zero_writer hn) (fun _ => Nat.two_pow_pos _)
  have hcnt : Writes s (fun a => lowBits (n a) (rot a).count) := hcnt_pred.1
  have hpred0 : Tests s (fun a => (rot a).prediction 0) := hcnt_pred.2.2
  refine ⟨enc, cap, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((Counts.constant s 4).mul hn).add (Counts.constant s 3)).add
      ((Counts.constant s 2).mul hr)).add hm
  · exact (zero_writer hn).pair
      ((sum_writer hn hcnt (lowBits_of_counts hn (Counts.constant s 1))).pair (hr.pair hm))
  · intro O a i hi
    obtain ⟨_, _, hrr, hrm⟩ := breakpointProtocol_invariant rounds calls rot query offset O a i hi
    simp only [enc, cap, frame, List.length_append, ThresholdEncoding.unary_length,
      lowBits, List.length_ofFn, List.length_replicate]
    omega
  · -- batch
    obtain ⟨sa, stW⟩ := read_frame
      (w := fun z : P.RoundDomain => s z.val.1)
      (r := fun z => enc z.val.1 z.val.2.2) (Writes.input _)
    obtain ⟨loW, lenW, remRW, remMW⟩ := unpackState (n := fun z : P.RoundDomain => n z.val.1)
      (st := fun z => z.val.2.2) stW
    have nW := hn.pull (fun z : P.RoundDomain => z.val.1) sa
    have kW := batchSize_counts remRW remMW
    have hinv (z : P.RoundDomain) :
        1 ≤ z.val.2.2.len ∧ z.val.2.2.lo + z.val.2.2.len ≤ (rot z.val.1).count + 1 ∧
        z.val.2.2.remR = rounds z.val.1 - z.val.2.1 ∧ z.val.2.2.remM ≤ calls z.val.1 := by
      obtain ⟨hilt, O, hst⟩ := z.property
      simpa [P, ← hst] using breakpointProtocol_invariant rounds calls rot query offset
        O z.val.1 z.val.2.1 hilt.le
    have flen (z : P.RoundDomain) : z.val.2.2.len < 2 ^ n z.val.1 := by
      have := (hinv z).2.1; have := (rot z.val.1).count_le; have := fa1 z.val.1; omega
    have actW := activeCount_counts nW lenW flen kW
    let act (z : P.RoundDomain) := activeCount z.val.2.2.len (batchSize z.val.2.2.remR z.val.2.2.remM)
    apply frameWords_writer actW
    have nR := nW.row act
    have loR := loW.row act
    have lenR := lenW.row act
    have kR := kW.row act
    have jR := Counts.column (fun z : P.RoundDomain => frame (s z.val.1) (enc z.val.1 z.val.2.2)) act
    have offR := splitOffset_writer nR lenR (fun y => flen y.1) kR (jR.add (Counts.constant _ 1))
    have sumR := sum_writer nR loR offR
    have cutR := sub_bits nR sumR (lowBits_of_counts nR (Counts.constant _ 1))
      (fun y => by
        obtain ⟨_, hhi⟩ := splitOffset_active_bounds y.2.isLt
        have := (hinv y.1).2.1; have := (rot y.1.val.1).count_le; have := fa1 y.1.val.1; omega)
      (fun y => by have := fa1 y.1.val.1; omega)
    let saR := sa.row act
    have pickR := (breakpoint_clock nR (fun y => rot y.1.val.1)
      (hrotA.pull _ saR) (hrotM.pull _ saR) (hrotU.pull _ saR) (hrotD.pull _ saR)
      (fun y => fit y.1.val.1)
      (fun y => y.1.val.2.2.lo + splitOffset y.1.val.2.2.len
        (batchSize y.1.val.2.2.remR y.1.val.2.2.remM) (y.2.val + 1) - 1)
      cutR
      (fun y => by
        obtain ⟨_, hhi⟩ := splitOffset_active_bounds y.2.isLt
        have := (hinv y.1).2.1; have := (rot y.1.val.1).count_le; have := fa1 y.1.val.1; omega)).2.1
    let toQ (y : Rows act) : { p : A × Nat // 1 ≤ p.2 ∧ p.2 ≤ (rot p.1).a } :=
      ⟨(y.1.val.1, (rot y.1.val.1).pick (y.1.val.2.2.lo + splitOffset y.1.val.2.2.len
        (batchSize y.1.val.2.2.remR y.1.val.2.2.remM) (y.2.val + 1) - 1)), by
        obtain ⟨hlo, hhi⟩ := splitOffset_active_bounds y.2.isLt
        have := (hinv y.1).2.1
        have hchg := ((rot y.1.val.1).pick_iff _).mpr
          ⟨y.1.val.2.2.lo + splitOffset y.1.val.2.2.len
            (batchSize y.1.val.2.2.remR y.1.val.2.2.remM) (y.2.val + 1) - 1, by omega, rfl⟩
        exact ⟨hchg.1, hchg.2.1⟩⟩
    exact hq.pull toQ (saR.pair pickR)
  · -- step
    obtain ⟨inner, repW⟩ := read_frame
      (w := fun z : P.StepDomain => frame (s z.val.1) (enc z.val.1 z.val.2.2.1))
      (r := fun z => z.val.2.2.2) (Writes.input _)
    obtain ⟨sa, stW⟩ := read_frame
      (w := fun z : P.StepDomain => s z.val.1)
      (r := fun z => enc z.val.1 z.val.2.2.1) inner
    obtain ⟨loW, lenW, remRW, remMW⟩ := unpackState (n := fun z : P.StepDomain => n z.val.1)
      (st := fun z => z.val.2.2.1) stW
    have nW := hn.pull (fun z : P.StepDomain => z.val.1) sa
    have kW := batchSize_counts remRW remMW
    have yesW := countTrue_counts repW
    have hinv (z : P.StepDomain) :
        1 ≤ z.val.2.2.1.len ∧ z.val.2.2.1.lo + z.val.2.2.1.len ≤ (rot z.val.1).count + 1 ∧
        z.val.2.2.1.remR = rounds z.val.1 - z.val.2.1 ∧ z.val.2.2.1.remM ≤ calls z.val.1 := by
      obtain ⟨hilt, O, hst, _⟩ := z.property
      simpa [P, ← hst] using breakpointProtocol_invariant rounds calls rot query offset
        O z.val.1 z.val.2.1 hilt.le
    have flen (z : P.StepDomain) : z.val.2.2.1.len < 2 ^ n z.val.1 := by
      have := (hinv z).2.1; have := (rot z.val.1).count_le; have := fa1 z.val.1; omega
    have hyes (z : P.StepDomain) : z.val.2.2.2.count true ≤
        batchSize z.val.2.2.1.remR z.val.2.2.1.remM := by
      obtain ⟨_, O, _, hrep⟩ := z.property
      have h1 : z.val.2.2.2.count true ≤ z.val.2.2.2.length := List.count_le_length
      have h2 : z.val.2.2.2.length = activeCount z.val.2.2.1.len
          (batchSize z.val.2.2.1.remR z.val.2.2.1.remM) := by
        rw [hrep]; simp [P, breakpointProtocol]
      exact (h1.trans_eq h2).trans (activeCount_le _ _)
    have offW := splitOffset_writer nW lenW flen kW yesW
    have loNew := sum_writer nW loW offW
    have lenNew := chunkLen_writer nW lenW flen kW yesW hyes
    have rNew := remRW.sub (Counts.constant _ 1)
    have mNew := remMW.sub kW
    exact loNew.pair (lenNew.pair (rNew.pair mNew))
  · -- finish
    obtain ⟨sa, stW⟩ := read_frame
      (w := fun z : P.FinalDomain => s z.val.1)
      (r := fun z => enc z.val.1 z.val.2) (Writes.input _)
    obtain ⟨loW, _, _, _⟩ := unpackState (n := fun z : P.FinalDomain => n z.val.1)
      (st := fun z => z.val.2) stW
    have nz (z : P.FinalDomain) : 0 < n z.val.1 := by
      by_contra! h
      have hf := fit z.val.1
      rw [show n z.val.1 = 0 by omega, pow_zero] at hf
      omega
    have parW := low_digit loW (fun z => ⟨0, nz z⟩) (Counts.constant _ 0)
    have offW : Tests _ (fun z : P.FinalDomain => offset z.val.1) :=
      hoff.pull (fun z : P.FinalDomain => z.val.1) sa
    have p0W : Tests _ (fun z : P.FinalDomain => (rot z.val.1).prediction 0) :=
      hpred0.pull (fun z : P.FinalDomain => z.val.1) sa
    refine (offW.xor (p0W.xor parW)).same fun z => ?_
    change Bool.xor (offset z.val.1) (Bool.xor ((rot z.val.1).prediction 0) (z.val.2.lo.testBit 0)) =
      Bool.xor (offset z.val.1) (Bool.xor ((rot z.val.1).prediction 0) (z.val.2.lo % 2 == 1))
    congr 2
    rw [Nat.testBit_zero]
    exact Bool.eq_iff_iff.mpr (by simp)

end BreakpointProtocol

section SamplingProbability

private theorem count_even_lt (m s : Nat) (h : 2 * s ≤ m) :
    eventCount (Fin m) (fun y => y.val < 2 * s ∧ y.val % 2 = 0) = s := by
  classical
  let f : Fin s → Fin m := fun j => ⟨2 * j.val, by omega⟩
  have heq : (Finset.univ.filter fun y : Fin m => y.val < 2 * s ∧ y.val % 2 = 0) =
      Finset.univ.image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨y.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
  unfold eventCount
  have heq' : @Finset.filter (Fin m) (fun y => y.val < 2 * s ∧ y.val % 2 = 0)
      (Classical.decPred _) Finset.univ = Finset.univ.image f := by convert heq
  rw [heq', Finset.card_image_of_injective Finset.univ (fun x y hxy => Fin.ext (by
      have := congrArg Fin.val hxy; dsimp [f] at this; omega)),
    Finset.card_fin]

private def shiftEquiv (m v : Nat) (hm : 0 < m) : Fin m ≃ Fin m where
  toFun u := ⟨(v + u.val) % m, Nat.mod_lt _ hm⟩
  invFun y := ⟨(y.val + (m - v % m)) % m, Nat.mod_lt _ hm⟩
  left_inv u := by
    apply Fin.ext; dsimp only
    have hv := Nat.mod_lt v hm
    have hdv := Nat.div_add_mod v m
    rw [Nat.mod_add_mod,
      show v + u.val + (m - v % m) = u.val + m * (v / m + 1) by
        rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
  right_inv y := by
    apply Fin.ext; dsimp only
    have hv := Nat.mod_lt v hm
    have hdv := Nat.div_add_mod v m
    rw [Nat.add_mod_mod,
      show v + (y.val + (m - v % m)) = y.val + m * (v / m + 1) by
        rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]

theorem rotAt_prob (a K v : Nat) (hK : K ≤ a) (offset : Bool) :
    prob (fun u : Fin (rotPeriod a K) =>
      Bool.xor offset ((rotAt a K hK u).prediction v) = Bool.xor offset (v % 2 == 1)) =
      optimalSuccess a K := by
  classical
  have hm : 0 < rotPeriod a K := rotPeriod_pos a K
  have hiff (u : Fin (rotPeriod a K)) :
      (Bool.xor offset ((rotAt a K hK u).prediction v) = Bool.xor offset (v % 2 == 1)) ↔
        ¬ ((shiftEquiv (rotPeriod a K) v hm u).val < rotSpan a K ∧
           (shiftEquiv (rotPeriod a K) v hm u).val % 2 = 0) := by
    simp only [rotAt, Rotation.prediction, Rotation.mask, shiftEquiv, Equiv.coe_fn_mk]
    cases offset <;> cases (v % 2 == 1) <;>
      by_cases h : (v + u.val) % rotPeriod a K < rotSpan a K ∧
        (v + u.val) % rotPeriod a K % 2 = 0 <;> simp [h]
  have hcomp : eventCount (Fin (rotPeriod a K))
      (fun u => Bool.xor offset ((rotAt a K hK u).prediction v) = Bool.xor offset (v % 2 == 1)) +
      eventCount (Fin (rotPeriod a K))
      (fun u => (shiftEquiv (rotPeriod a K) v hm u).val < rotSpan a K ∧
        (shiftEquiv (rotPeriod a K) v hm u).val % 2 = 0) = rotPeriod a K := by
    let p (u : Fin (rotPeriod a K)) :=
      Bool.xor offset ((rotAt a K hK u).prediction v) = Bool.xor offset (v % 2 == 1)
    let q (u : Fin (rotPeriod a K)) :=
      (shiftEquiv (rotPeriod a K) v hm u).val < rotSpan a K ∧
        (shiftEquiv (rotPeriod a K) v hm u).val % 2 = 0
    have hpq : eventCount (Fin (rotPeriod a K)) p = eventCount (Fin (rotPeriod a K)) (fun u => ¬ q u) :=
      congrArg (eventCount _) (funext fun u => propext (hiff u))
    change eventCount _ p + eventCount _ q = rotPeriod a K
    rw [hpq, eventCount, eventCount, Nat.add_comm]
    have hf1 := Finset.card_filter_add_card_filter_not (s := Finset.univ (α := Fin (rotPeriod a K))) q
    rw [Finset.card_fin] at hf1
    convert hf1
  have hbad : eventCount (Fin (rotPeriod a K))
      (fun u => (shiftEquiv (rotPeriod a K) v hm u).val < rotSpan a K ∧
        (shiftEquiv (rotPeriod a K) v hm u).val % 2 = 0) = rotSpan a K / 2 := by
    rw [eventCount_card,
      Nat.card_congr ((shiftEquiv (rotPeriod a K) v hm).subtypeEquiv
        (q := fun y : Fin (rotPeriod a K) => y.val < rotSpan a K ∧ y.val % 2 = 0)
        (fun _ => Iff.rfl)),
      ← eventCount_card]
    have hev : 2 * (rotSpan a K / 2) = rotSpan a K := by unfold rotSpan; split <;> omega
    have hsp : rotSpan a K ≤ rotPeriod a K := by
      unfold rotSpan rotPeriod; split <;> [split <;> omega; split <;> omega]
    simpa only [hev] using count_even_lt (rotPeriod a K) (rotSpan a K / 2) (by omega)
  have hgood : eventCount (Fin (rotPeriod a K))
      (fun u => Bool.xor offset ((rotAt a K hK u).prediction v) = Bool.xor offset (v % 2 == 1)) =
      rotPeriod a K - rotSpan a K / 2 := by omega
  unfold prob optimalSuccess
  rw [hgood, Fintype.card_fin]
  by_cases ha : a = 0
  · subst ha
    have : K = 0 := by omega
    subst this
    simp [rotPeriod, rotSpan]
  · simp only [ha, ↓reduceIte]
    by_cases he : (a - K) % 2 = 0
    · simp [rotPeriod, rotSpan, ha, he]
    · simp [rotPeriod, rotSpan, ha, he]

theorem sampleRotation_failure_eq (a K b t : Nat) (hfit : rotPeriod a K ≤ 2 ^ b) :
    let e := binaryBlock (d := rotPeriod a K) (r := 2 ^ b - rotPeriod a K) (Nat.add_sub_of_le hfit)
    prob (fun coins : Transcript (t * b) => attempt e t coins = none) =
      (((2 ^ b - rotPeriod a K : Nat) : ℝ) / (2 : ℝ) ^ b) ^ t := by
  dsimp only
  let d := rotPeriod a K
  let r := 2 ^ b - d
  have size : d + r = 2 ^ b := Nat.add_sub_of_le hfit
  let e := binaryBlock (d := d) (r := r) size
  let te : Transcript (t * b) ≃ Tape d r t :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => e))
  have hfib : eventCount (Transcript (t * b)) (fun x => attempt e t x = none) = r ^ t := by
    rw [eventCount_card]
    have hbij : { x : Transcript (t * b) // attempt e t x = none } ≃
        { u : Tape d r t // first u = none } :=
      te.subtypeEquiv (fun x => Iff.rfl)
    rw [Nat.card_congr hbij, failed_tapes_card]
  have hcard : Fintype.card (Transcript (t * b)) = (2 ^ b) ^ t := by
    simp [pow_mul, Nat.mul_comm]
  unfold prob
  rw [hfib, hcard]
  push_cast
  rw [div_pow]

theorem sampleRotation_prob (a K b t v : Nat) (hK : K ≤ a) (hfit : rotPeriod a K ≤ 2 ^ b)
    (offset : Bool) :
    |prob (fun coins : Transcript (t * b) =>
        Bool.xor offset ((sampleRotation a K b t hK hfit coins).prediction v) =
          Bool.xor offset (v % 2 == 1)) - optimalSuccess a K| ≤
      (((2 ^ b - rotPeriod a K : Nat) : ℝ) / (2 : ℝ) ^ b) ^ t := by
  let e := binaryBlock (d := rotPeriod a K) (r := 2 ^ b - rotPeriod a K) (Nat.add_sub_of_le hfit)
  rw [← rotAt_prob a K v hK offset, ← sampleRotation_failure_eq a K b t hfit]
  exact distribution_error e t ⟨0, rotPeriod_pos a K⟩
    (fun u => Bool.xor offset ((rotAt a K hK u).prediction v) = Bool.xor offset (v % 2 == 1))

theorem sampleRotation_prob_half (a K b t v : Nat) (hK : K ≤ a) (hfit : rotPeriod a K ≤ 2 ^ b)
    (hhalf : 2 * (2 ^ b - rotPeriod a K) ≤ 2 ^ b) (offset : Bool) :
    |prob (fun coins : Transcript (t * b) =>
        Bool.xor offset ((sampleRotation a K b t hK hfit coins).prediction v) =
          Bool.xor offset (v % 2 == 1)) - optimalSuccess a K| ≤ (1 / 2 : ℝ) ^ t := by
  refine (sampleRotation_prob a K b t v hK hfit offset).trans ?_
  have hp : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  apply pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hp.le)
  rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2), one_mul]
  have : ((2 ^ b - rotPeriod a K : Nat) : ℝ) * 2 ≤ (2 : ℝ) ^ b := by exact_mod_cast (by omega : (2 ^ b - rotPeriod a K) * 2 ≤ 2 ^ b)
  exact this

/-- Uniform polynomial-time construction of the sampled rotation parameters
in `lowBits n` from the rank budget `a`, round/query budgets `(r, m)`, and fair coins. -/
theorem sampleRotation_writer {A : Type} {s : A → List Bool} {n a r m b t : A → Nat}
    (hn : Counts s n) (ha : Writes s (fun x => lowBits (n x) (a x)))
    (hr : Counts s r) (hm : Counts s m) (hb : Counts s b) (ht : Counts s t)
    (fit : ∀ x, 2 * (a x + 1) < 2 ^ n x)
    (hfit : ∀ x, rotPeriod (a x) (rotK (a x) (r x) (m x)) ≤ 2 ^ b x)
    (coins : ∀ x, Transcript (t x * b x))
    (hcoins : Writes s (fun x => List.ofFn (coins x))) :
    let rot (x : A) := sampleRotation (a x) (rotK (a x) (r x) (m x)) (b x) (t x)
      (rotK_le _ _ _) (hfit x) (coins x)
    Writes s (fun x => lowBits (n x) (rot x).m) ∧
    Writes s (fun x => lowBits (n x) (rot x).u) ∧
    Writes s (fun x => lowBits (n x) (rot x).d) := by
  dsimp only
  have fa (x : A) : a x < 2 ^ n x := by have := fit x; omega
  have fa1 (x : A) : a x + 1 < 2 ^ n x := by have := fit x; omega
  have f1 (x : A) : 1 < 2 ^ n x := by have := fit x; omega
  have nz (x : A) : 0 < n x := by
    by_contra! h; have := fit x; rw [show n x = 0 by omega, pow_zero] at this; omega
  have oneW := lowBits_of_counts hn (Counts.constant s 1)
  have a1W := sum_writer hn ha oneW
  have capW := cappedCapacity_writer hn a1W fa1 hr hm
  have fcap (x : A) : cappedCapacity (a x + 1) (r x) (m x) < 2 ^ n x := by
    rw [cappedCapacity_eq]; exact (min_le_right _ _).trans_lt (fa1 x)
  have kW : Writes s (fun x => lowBits (n x) (rotK (a x) (r x) (m x))) :=
    (sub_bits hn capW oneW fcap f1).eq fun x => by rw [rotK_eq_capped]
  have fk (x : A) : rotK (a x) (r x) (m x) < 2 ^ n x := (rotK_le _ _ _).trans_lt (fa x)
  have diffW := sub_bits hn ha kW fa fk
  have fdiff (x : A) : a x - rotK (a x) (r x) (m x) < 2 ^ n x := (Nat.sub_le _ _).trans_lt (fa x)
  have oddT := low_digit diffW (fun x => ⟨0, nz x⟩) (Counts.constant s 0)
  have evenT : Tests s (fun x => decide ((a x - rotK (a x) (r x) (m x)) % 2 = 0)) :=
    oddT.not.same fun x => Bool.eq_iff_iff.mpr (by simp [Nat.testBit_zero])
  have zeroT := lowBits_eq ha (zero_writer hn) fa (fun _ => Nat.two_pow_pos _)
  have perW : Writes s (fun x => lowBits (n x) (rotPeriod (a x) (rotK (a x) (r x) (m x)))) :=
    (Writes.branch zeroT oneW (Writes.branch evenT ha a1W)).eq fun x => by
      simp only [rotPeriod, decide_eq_true_eq]
      split
      · rfl
      · split <;> rfl
  have fper (x : A) : rotPeriod (a x) (rotK (a x) (r x) (m x)) < 2 ^ n x := by
    unfold rotPeriod; split <;> [exact f1 x; split <;> [exact fa x; exact fa1 x]]
  have spanW : Writes s (fun x => lowBits (n x) (rotSpan (a x) (rotK (a x) (r x) (m x)))) :=
    (Writes.branch evenT diffW (sum_writer hn diffW oneW)).eq fun x => by
      simp only [rotSpan, decide_eq_true_eq]
      split <;> rfl
  have perB := lowBits_resize (hb.add (Counts.constant s 1)) perW fper
  have uB := sample_writer hb ht perB (fun x => Nat.add_sub_of_le (hfit x))
    (fun x => rotPeriod_pos _ _) coins hcoins
  have uW := lowBits_resize hn uB (fun x => Fin.isLt _ |>.trans_le (hfit x))
  exact ⟨perW, uW, spanW⟩

end SamplingProbability

end NPOracle.MultiRoundSim
