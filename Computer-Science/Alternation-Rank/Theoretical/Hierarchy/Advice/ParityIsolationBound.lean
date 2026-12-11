import Theoretical.Hierarchy.Advice.ParityIsolation

namespace NPOracle.ParityIsolation

private noncomputable def tapesWith {n k : Nat} (event : Tape n k → Prop) : Finset (Tape n k) :=
  @Finset.filter (Tape n k) event (fun _ => Classical.propDecidable _) Finset.univ

private theorem mem_tapesWith {n k : Nat} {event : Tape n k → Prop} {tape : Tape n k} :
    tape ∈ tapesWith event ↔ event tape := by
  simp only [tapesWith, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem distinct_survivors_disjoint {n k : Nat} (witnesses : Finset (Vector n)) :
    Set.PairwiseDisjoint (↑witnesses : Set (Vector n))
      (fun x => tapesWith (fun (tape : Tape n k) => survivors witnesses tape = {x})) := by
  classical
  intro x _ y _ hxy
  apply Finset.disjoint_left.mpr
  intro tape hx hy
  have he := (mem_tapesWith.mp hx).symm.trans (mem_tapesWith.mp hy)
  exact hxy (Finset.singleton_inj.mp he)

private theorem count_by_witness {n k : Nat} (witnesses : Finset (Vector n)) :
    eventCount (Tape n k) (fun tape => (survivors witnesses tape).card = 1) =
      ∑ x ∈ witnesses, eventCount (Tape n k) (fun tape => survivors witnesses tape = {x}) := by
  classical
  let isolate (x : Vector n) := tapesWith (fun (tape : Tape n k) => survivors witnesses tape = {x})
  have h : tapesWith (fun (tape : Tape n k) => (survivors witnesses tape).card = 1) =
      witnesses.biUnion isolate := by
    ext tape
    simp only [isolate, tapesWith, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.card_eq_one]
    constructor
    · rintro ⟨x, hx⟩
      have hmem : x ∈ survivors witnesses tape := by rw [hx]; exact Finset.mem_singleton_self x
      exact ⟨x, (Finset.mem_filter.mp hmem).1, hx⟩
    · rintro ⟨x, _, hx⟩
      exact ⟨x, hx⟩
  change (tapesWith _).card = ∑ x ∈ witnesses, (isolate x).card
  rw [h, Finset.card_biUnion (distinct_survivors_disjoint (k := k) witnesses)]

private theorem hit_or_collide {n k : Nat} (witnesses : Finset (Vector n)) {x : Vector n} (hx : x ∈ witnesses) :
    eventCount (Tape n k) (fun tape => hashValue tape x = 0) ≤
      eventCount (Tape n k) (fun tape => survivors witnesses tape = {x}) +
        ∑ y ∈ witnesses.erase x, eventCount (Tape n k) (fun tape => hashValue tape x = 0 ∧ hashValue tape y = 0) := by
  classical
  let hit := tapesWith (fun (tape : Tape n k) => hashValue tape x = 0)
  let isolated := tapesWith (fun (tape : Tape n k) => survivors witnesses tape = {x})
  let both (y : Vector n) := tapesWith (fun (tape : Tape n k) => hashValue tape x = 0 ∧ hashValue tape y = 0)
  let collision := (witnesses.erase x).biUnion both
  have sub : hit ⊆ isolated ∪ collision := by
    intro tape ht
    have hhit := mem_tapesWith.mp ht
    have hsurvive : x ∈ survivors witnesses tape := Finset.mem_filter.mpr ⟨hx, hhit⟩
    by_cases h : survivors witnesses tape = {x}
    · exact Finset.mem_union_left _ (mem_tapesWith.mpr h)
    · apply Finset.mem_union_right
      have other : ∃ y ∈ survivors witnesses tape, y ≠ x := by
        by_contra! hall
        apply h
        exact Finset.Subset.antisymm (fun y hy => Finset.mem_singleton.mpr (hall y hy))
          (Finset.singleton_subset_iff.mpr hsurvive)
      obtain ⟨y, hy, hyx⟩ := other
      have ⟨hymem, hyzero⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hymem⟩,
        mem_tapesWith.mpr ⟨hhit, hyzero⟩⟩
  change hit.card ≤ isolated.card + ∑ y ∈ witnesses.erase x, (both y).card
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

private theorem scaled_isolation {n : Nat} (k : Nat) (witnesses : Finset (Vector n)) :
    Fintype.card (Tape n k) * witnesses.card * 2 ^ k ≤
      eventCount (Tape n k) (fun tape => (survivors witnesses tape).card = 1) * (2 ^ k * 2 ^ k) +
        Fintype.card (Tape n k) * witnesses.card * witnesses.card := by
  classical
  let Q := 2 ^ k
  let N := Fintype.card (Tape n k)
  let isolated (x : Vector n) := eventCount (Tape n k) (fun tape => survivors witnesses tape = {x})
  have each (x : Vector n) (hx : x ∈ witnesses) : N * Q ≤ isolated x * (Q * Q) + N * witnesses.card := by
    have count := Nat.mul_le_mul_right (Q * Q) (hit_or_collide (k := k) witnesses hx)
    rw [Nat.add_mul, Finset.sum_mul] at count
    have hs : (∑ y ∈ witnesses.erase x,
        eventCount (Tape n k) (fun tape => hashValue tape x = 0 ∧ hashValue tape y = 0) * (Q * Q)) =
        (witnesses.erase x).card * N := by
      calc
        _ = ∑ _ ∈ witnesses.erase x, N := Finset.sum_congr rfl fun y hy =>
          zero_bucket_pair_fiber k (Finset.mem_erase.mp hy).1.symm
        _ = _ := by simp
    rw [hs, ← Nat.mul_assoc, zero_bucket_fiber k x] at count
    have hsmall := Nat.mul_le_mul_left N (Finset.card_le_card (Finset.erase_subset x witnesses))
    calc
      _ ≤ isolated x * (Q * Q) + (witnesses.erase x).card * N := count
      _ ≤ _ := by rw [Nat.mul_comm (witnesses.erase x).card N]; exact Nat.add_le_add_left hsmall _
  have sum := Finset.sum_le_sum each
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul] at sum
  have hisolated : (∑ x ∈ witnesses, isolated x) =
      eventCount (Tape n k) (fun tape => (survivors witnesses tape).card = 1) := (count_by_witness witnesses).symm
  rw [hisolated] at sum
  change N * witnesses.card * Q ≤ _
  rw [show N * witnesses.card * Q = witnesses.card * (N * Q) by ac_rfl,
    show N * witnesses.card * witnesses.card = witnesses.card * (N * witnesses.card) by ac_rfl]
  exact sum

/-- At any width placing the expected bucket load between a quarter and
a half, a uniform affine hash isolates an accepting witness on at least
one eighth of all binary random tapes. -/
theorem isolation_at_width {n k : Nat} (witnesses : Finset (Vector n))
    (hsmall : 2 * witnesses.card ≤ 2 ^ k) (hlarge : 2 ^ k ≤ 4 * witnesses.card) :
    Fintype.card (Tape n k) ≤ 8 * eventCount (Tape n k) (fun tape => (survivors witnesses tape).card = 1) := by
  let q := 2 ^ k
  let m := witnesses.card
  let N := Fintype.card (Tape n k)
  let ok := eventCount (Tape n k) (fun tape => (survivors witnesses tape).card = 1)
  change N ≤ 8 * ok
  change 2 * m ≤ q at hsmall
  change q ≤ 4 * m at hlarge
  have hscaled : N * m * q ≤ ok * (q * q) + N * m * m := scaled_isolation k witnesses
  have hmq : m ≤ q := by omega
  have hgap : N * m * (q - m) ≤ ok * (q * q) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have bound : q * q ≤ 8 * (m * (q - m)) := by
    calc
      q * q ≤ (4 * m) * (2 * (q - m)) := Nat.mul_le_mul hlarge (by omega)
      _ = _ := by ring
  have hmul : N * (q * q) ≤ (8 * ok) * (q * q) := by
    calc
      _ ≤ N * (8 * (m * (q - m))) := Nat.mul_le_mul_left N bound
      _ = 8 * (N * m * (q - m)) := by ac_rfl
      _ ≤ 8 * (ok * (q * q)) := Nat.mul_le_mul_left 8 hgap
      _ = _ := by rw [Nat.mul_assoc]
  have hq : 0 < q := Nat.pow_pos (by decide)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hq hq)

/-- A satisfiable length-`n` Boolean witness relation has at least one
useful hash width among `0,…,n+2`, independent of how many witnesses there
are. An empty relation remains empty on every tape. -/
theorem exists_isolation_width {n : Nat} (witnesses : Finset (Vector n)) (hw : witnesses.Nonempty) :
    ∃ k ≤ n + 2,
      Fintype.card (Tape n k) ≤ 8 * eventCount (Tape n k) (fun tape => (survivors witnesses tape).card = 1) := by
  let m := witnesses.card
  have hm : m ≠ 0 := (Finset.card_pos.mpr hw).ne'
  have hmn : m ≤ 2 ^ n := by
    simpa only [Vector, Fintype.card_fun, ZMod.card, Fintype.card_fin] using
      (Finset.card_le_univ witnesses)
  refine ⟨Nat.log 2 m + 2, Nat.add_le_add_right ?_ 2, isolation_at_width witnesses ?_ ?_⟩
  · have h := (Nat.pow_log_le_self 2 hm).trans hmn
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    change 2 * m ≤ 2 ^ (Nat.log 2 m + 2)
    rw [show Nat.log 2 m + 2 = (Nat.log 2 m).succ + 1 by omega, pow_succ]
    omega
  · change 2 ^ (Nat.log 2 m + 2) ≤ 4 * m
    rw [pow_add]
    exact (Nat.mul_le_mul_right 4 (Nat.pow_log_le_self 2 hm)).trans_eq (Nat.mul_comm _ _)

end NPOracle.ParityIsolation
