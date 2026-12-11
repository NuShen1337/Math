import Theoretical.Hierarchy.H2.H2ProductSearch
import Theoretical.Hierarchy.H2.H2FirstAssignment

namespace NPOracle.H2Lowness.ParityFilter.Probe.Sampler

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue LocalCert H2Closure.FirstAssignment
open AdaptiveSATBlocks (readTable readPair)

/-- Number of translates needed for density at least 1/p. -/
def translations (d p : Nat) := p * (d + 1)

private abbrev xorGroup (d : Nat) : Group (Transcript d) where
  mul := offset
  one := fun _ => false
  inv := id
  mul_assoc a b c := by
    funext j
    exact Bool.xor_assoc _ _ _
  one_mul a := by funext j; exact Bool.false_xor _
  mul_one a := by funext j; exact Bool.xor_false _
  inv_mul_cancel a := by funext j; exact Bool.xor_self _

private theorem first_term (n a p : Nat) (le : a ≤ n) :
    ((n - a) + p * a) * (n - a) ^ p ≤ (n - a) * n ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    let b := n - a
    have eq : n = b + a := by unfold b; omega
    have arith : b * (b + (p + 1) * a) ≤ (b + p * a) * n := by
      rw [eq]
      nlinarith [Nat.zero_le (p * a ^ 2)]
    rw [pow_succ, pow_succ]
    change (b + (p + 1) * a) * (b ^ p * b) ≤ b * (n ^ p * n)
    calc
      _ = b ^ p * (b * (b + (p + 1) * a)) := by ring
      _ ≤ b ^ p * ((b + p * a) * n) := Nat.mul_le_mul_left _ arith
      _ = ((b + p * a) * b ^ p) * n := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ ih).trans_eq (mul_assoc _ _ _)

private theorem enough (n a p d : Nat) (pow : n = 2 ^ d) (le : a ≤ n) (mass : n ≤ p * a) :
    n * (n - a) ^ translations d p < n ^ translations d p := by
  have pos : 0 < n := pow ▸ by positivity
  have half : 2 * (n - a)^p ≤ n^p := by
    by_cases h : n - a = 0
    · have hp : p ≠ 0 := by rintro rfl; simp at mass; omega
      simp [h, zero_pow hp]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega : (n - a) * 2 ≤ (n - a) + p * a)).trans
      (first_term n a p le)
  unfold translations
  rw [pow_mul, pow_mul]
  have strict : n < 2 ^ (d + 1) := by rw [pow_succ, ← pow]; omega
  rcases eq_or_ne (n - a) 0 with h | h
  · have hp : p ≠ 0 := by rintro rfl; simp at mass; omega
    simp only [h, zero_pow hp, zero_pow (Nat.succ_ne_zero _), mul_zero]
    positivity
  exact (Nat.mul_lt_mul_of_pos_right strict (pow_pos (pow_pos (Nat.pos_of_ne_zero h) _) _)).trans_le
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left half _)

variable {d p : Nat}

def covered (f : Transcript d → Bool) (p : Nat) :=
  ∃ x : Transcript (translations d p * d),
    ∀ y : Transcript d, ∃ i : Fin (translations d p), f (offset y (readTable x i)) = true

theorem cover (f : Transcript d → Bool)
    (mass : Fintype.card (Transcript d) ≤ p * eventCount _ (fun z => f z = true)) :
    covered f p := by
  let : Group (Transcript d) := xorGroup d
  let A := Finset.univ.filter (fun z => f z = true)
  have eq : eventCount _ (fun z => f z = true) = A.card := by
    unfold eventCount A
    congr
  rw [eq] at mass
  have large := enough _ A.card _ d (by simp [Transcript]) (Finset.card_le_univ A) mass
  obtain ⟨s, hs⟩ := loud_acceptance_has_cover A (translations d p) large
  refine ⟨tableEquiv _ _ s, fun y => ?_⟩
  obtain ⟨i, hi⟩ := hs y
  refine ⟨i, ?_⟩
  rw [readTable_tableEquiv]
  exact (Finset.mem_filter.mp hi).2

theorem covered_count (f : Transcript d → Bool) (pass : covered f p) :
    Fintype.card (Transcript d) ≤ translations d p * eventCount _ (fun z => f z = true) := by
  let : Group (Transcript d) := xorGroup d
  let A := Finset.univ.filter (fun z => f z = true)
  have eq : eventCount _ (fun z => f z = true) = A.card := by
    unfold eventCount A
    congr
  rw [eq]
  obtain ⟨x, hx⟩ := pass
  refine Nat.le_of_not_gt fun lt => small_acceptance_has_no_cover A _ lt ⟨readTable x, ?_⟩
  intro y
  obtain ⟨i, hi⟩ := hx y
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

variable {b : Nat}

/-- Count successful seeds only. Arbitrarily many unsuccessful seeds
may produce the same transcript. -/
noncomputable def multiplicity (f : Transcript d → Bool) (tape : Transcript d → Transcript d)
    (r : Transcript d) := eventCount _ (fun z => f z = true ∧ tape z = r)

def outputs (f : Transcript d → Bool) (tape : Transcript d → Transcript d) (r : Transcript d) :=
  ∃ z, f z = true ∧ tape z = r

noncomputable def light (f : Transcript d → Bool) (tape : Transcript d → Transcript d)
    (b : Nat) (z : Transcript d) := f z && decide (multiplicity f tape (tape z) ≤ b)

def duplicate {l : Nat} (x : Transcript (l * d)) : Bool :=
  decide (∃ i : Fin l, ∃ j : Fin l, i.val ≠ j.val ∧
    List.ofFn (readTable x i) = List.ofFn (readTable x j))

def guard (f : Transcript d → Bool) (tape : Transcript d → Transcript d)
    (r : Transcript d) (x : Transcript ((b + 1) * d)) : Bool :=
  !(decide (∀ i : Fin (b + 1), (f (readTable x i) &&
      decide (List.ofFn (tape (readTable x i)) = List.ofFn r)) = true)) || duplicate x

private theorem guard_iff {f : Transcript d → Bool} {tape : Transcript d → Transcript d}
    (r : Transcript d) (x : Transcript ((b + 1) * d)) :
    guard f tape r x = true ↔
      (∀ i, f (readTable x i) = true ∧ tape (readTable x i) = r) →
      ¬ Function.Injective (readTable x : Fin (b+1) → Transcript d) := by
  simp only [guard, duplicate, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_true, decide_eq_true_eq, List.ofFn_inj]
  rw [← imp_iff_not_or]
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨i, j, ne, eq⟩ inj
    exact ne (congrArg Fin.val (inj eq))
  · intro fail
    by_contra! h
    exact fail fun i j eq => Fin.ext (Classical.byContradiction fun ne => h i j ne eq)

theorem light_iff (f : Transcript d → Bool) (tape : Transcript d → Transcript d)
    (r : Transcript d) : multiplicity f tape r ≤ b ↔ ∀ x, guard (b := b) f tape r x = true := by
  classical
  let T (r : Transcript d) := {z // f z = true ∧ tape z = r}
  have size (r : Transcript d) : eventCount _ (fun z => f z = true ∧ tape z = r) =
      Fintype.card (T r) := by rw [eventCount_card, Nat.card_eq_fintype_card]
  simp only [multiplicity, size, guard_iff]
  constructor
  · intro le x good inj
    let g (i : Fin (b+1)) : T r := ⟨readTable x i, good i⟩
    have large := Fintype.card_le_of_injective g (fun i j h => inj (congrArg Subtype.val h))
    rw [Fintype.card_fin] at large
    exact (Nat.not_lt_of_ge le) large
  · intro all
    by_contra! gt
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (b+1)) ≤ Fintype.card (T r) by rw [Fintype.card_fin]; exact gt)
    obtain ⟨x, hx⟩ := table_onto_bits _ _ fun i => (g i).val
    apply all x
    · rw [hx]
      exact fun i => (g i).property
    · rw [hx]
      exact fun i j e => g.injective (Subtype.ext e)

theorem count_by_output (f : Transcript d → Bool) (tape : Transcript d → Transcript d) :
    eventCount _ (fun z => f z = true) = ∑ r, multiplicity f tape r := by
  classical
  let E (w : Transcript d × Transcript d) := f w.1 = true ∧ tape w.1 = w.2
  have eq : eventCount _ E = eventCount _ (fun z => f z = true) := by
    rw [eventCount_pair, eventCount, Finset.card_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : f z = true
    · simp only [E, hz, true_and, ite_true, eventCount]
      suffices (Finset.univ.filter fun i => tape z = i) = {tape z} by
        rw [this, Finset.card_singleton]
      ext i
      simp [eq_comm]
    · simp [E, hz, eventCount]
  rw [← eq, ← eventCount_equiv (Equiv.prodComm _ _) E, eventCount_pair]
  rfl

theorem light_count (f : Transcript d → Bool) (tape : Transcript d → Transcript d) (r : Transcript d) :
    multiplicity (light f tape b) tape r =
      if multiplicity f tape r ≤ b then multiplicity f tape r else 0 := by
  have eq (z) : light f tape b z = true ∧ tape z = r ↔
      multiplicity f tape r ≤ b ∧ (f z = true ∧ tape z = r) := by
    by_cases h : tape z = r <;> simp [light, h, and_comm]
  unfold multiplicity at *
  simp only [eq]
  split
  · rename_i e
    simp [e]
  · rename_i e
    simp only [e, false_and]
    simp [eventCount]

/-- A large image guarantees coverage by successful seeds of small
multiplicity. There is no bound on the other fibers. -/
theorem light_mass (f : Transcript d → Bool) (tape : Transcript d → Transcript d)
    (many : Fintype.card (Transcript d) ≤ p * eventCount _ (outputs f tape)) :
    Fintype.card (Transcript d) ≤ 2 * p * eventCount _ (fun z => light f tape (2*p) z = true) := by
  classical
  have arith : 2 * p * eventCount _ (outputs f tape) ≤
      eventCount _ (fun z => f z = true) +
      2 * p * eventCount _ (fun z => light f tape (2*p) z = true) := by
    rw [count_by_output f tape, count_by_output _ tape, eventCount, Finset.card_filter,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [light_count]
    by_cases hit : outputs f tape r
    · simp only [hit, ite_true, mul_one]
      split
      · obtain ⟨z, good⟩ := hit
        have pos : 0 < multiplicity f tape r := by
          rw [multiplicity, eventCount_card, Nat.card_eq_fintype_card]
          exact Fintype.card_pos_iff.mpr ⟨⟨z, good⟩⟩
        exact (Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_left _ _)
      · omega
    · simp [hit]
  have cap := eventCount_le_card (fun z => f z = true)
  rw [mul_assoc 2 p (eventCount _ (outputs f tape))] at arith
  omega

theorem image_bound (f : Transcript d → Bool) (tape : Transcript d → Transcript d)
    (S : Transcript d → Prop) (good : ∀ z, f z = true → S (tape z)) :
    eventCount _ (fun z => light f tape b z = true) ≤ b * eventCount _ S := by
  classical
  rw [count_by_output _ tape, eventCount, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [light_count]
  by_cases yes : S r
  · simp only [yes, ite_true, mul_one]
    split <;> omega
  · have none (z) : ¬ (f z = true ∧ tape z = r) := by
      rintro ⟨hit, eq⟩
      exact yes (eq ▸ good z hit)
    simp [multiplicity, none, eventCount]

end NPOracle.H2Lowness.ParityFilter.Probe.Sampler
