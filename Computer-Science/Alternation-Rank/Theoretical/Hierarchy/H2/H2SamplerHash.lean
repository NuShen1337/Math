import Theoretical.Hierarchy.H2.H2SamplerCollapse
import Theoretical.LocalCert.LocalCertHash

namespace NPOracle.H2Lowness.ParityFilter.Probe.Sampler

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue LocalCert
open AdaptiveSATBlocks (readTable readPair)

private theorem truncate_bound {i m h n : Nat} (hh : 0 < h)
    (c : (i * h)^2 ≤ n * (i * h * (m + i))) :
    h * min m i ≤ 2 * m * n := by
  by_cases zi : i = 0
  · simp [zi]
  have hi := Nat.pos_of_ne_zero zi
  have rate : i * h ≤ n * (m + i) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hi hh)
    exact (show i * h * (i * h) = (i * h)^2 by ring).trans_le
      (c.trans_eq (by ring))
  rcases le_total m i with lt | lt
  · rw [min_eq_left lt]
    apply Nat.le_of_mul_le_mul_left _ hi
    calc
      _ = i * h * m := by ring
      _ ≤ n * (i+i) * m := Nat.mul_le_mul_right _ (rate.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by ring
  · rw [min_eq_right lt, mul_comm h]
    exact rate.trans ((Nat.mul_le_mul_left n (show m + i ≤ m + m by omega)).trans_eq (by ring))

/-- Equal marginals and a pairwise upper bound suffice for hitting
a bucket. The estimate uses integer counts throughout. -/
private theorem hit_bound {I H : Type} [Fintype I] [Fintype H] [Nonempty H]
    (E : I → H → Prop) (m : Nat)
    (one : ∀ i, m * eventCount _ (E i) = Fintype.card H)
    (two : ∀ i j, i ≠ j → m ^ 2 * eventCount H (fun h => E i h ∧ E j h) ≤ Fintype.card H) :
    Fintype.card H * min m (Fintype.card I) ≤ 2 * m * eventCount H (fun h => ∃ i, E i h) := by
  classical
  let atom (i : I) (h : H) : Nat := if E i h then 1 else 0
  let Z (h : H) := ∑ i, atom i h
  let A (h : H) : Nat := if ∃ i, E i h then 1 else 0
  have sumX (i) : (∑ h, atom i h) = eventCount _ (E i) := by
    rw [eventCount, Finset.card_filter]
  have first : (∑ h, A h * (m * Z h)) = Fintype.card I * Fintype.card H := by
    have collapse (h) : A h * (m * Z h) = m * Z h := by
      by_cases pos : ∃ i, E i h
      · simp [A, pos]
      have none : ∀ i, ¬ E i h := not_exists.mp pos
      simp [Z, atom, none]
    simp only [collapse, Z, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp [sumX, one]
  have pairs (i j : I) :
      m^2 * (∑ h, atom i h * atom j h) ≤ Fintype.card H + if i = j then m * Fintype.card H else 0 := by
    by_cases h : i = j
    · subst j
      have diag (w) : atom i w * atom i w = atom i w := by
        by_cases yes : E i w <;> simp [atom, yes]
      simp only [diag, sumX, pow_two, mul_assoc, one, ite_true]
      omega
    have eq : (∑ w, atom i w * atom j w) = eventCount _ (fun w => E i w ∧ E j w) := by
      rw [eventCount, Finset.card_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : E i w <;> simp [atom, hw]
    rw [eq, ite_eq_right h, add_zero]
    exact two i j h
  have moment : (∑ h, (m * Z h)^2) ≤
      Fintype.card I * Fintype.card H * (m + Fintype.card I) := by
    have form (h) : (m * Z h)^2 = m^2 * (∑ i, ∑ j, atom i h * atom j h) := by
      rw [mul_pow, pow_two (Z h)]
      simp only [Z, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have id : (∑ h, (m * Z h)^2) =
        ∑ i, ∑ j, m^2 * (∑ h, atom i h * atom j h) := by
      simp only [form, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [id]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pairs i j).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have hit : (∑ h, A h ^ 2) = eventCount H (fun h => ∃ i, E i h) := by
    rw [eventCount, Finset.card_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases e : ∃ i, E i h <;> simp [A, e]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A (fun h => m * Z h)
  rw [first, hit] at cs
  exact truncate_bound Fintype.card_pos (cs.trans (Nat.mul_le_mul_left _ moment))

abbrev Matrix (k d : Nat) := Transcript (k * d) × Transcript k

variable {k d : Nat}

def expand (h : Matrix k d) (s : Transcript d) : Transcript k := affineHash h.1 h.2 s

theorem bucket (d : Nat) (S : Transcript k → Prop) :
    Fintype.card (Matrix k d) *
        min (2^k) (Fintype.card (Transcript d) * eventCount _ S) ≤
      2 * 2^k * eventCount (Matrix k d) (fun h => ∃ s, S (expand h s)) := by
  classical
  let I := Transcript d × {z // S z}
  let E (i : I) (h : Matrix k d) := expand h i.1 = i.2.val
  have one (i) : 2^k * eventCount _ (E i) = Fintype.card (Matrix k d) :=
    affineHash_uniform _ _
  have two (i j : I) (ne : i ≠ j) : (2^k)^2 *
      eventCount (Matrix k d) (fun h => E i h ∧ E j h) ≤ Fintype.card (Matrix k d) := by
    by_cases e : i.1 = j.1
    · have no (h) : ¬ (E i h ∧ E j h) := by
        rintro ⟨hi, hj⟩
        apply ne
        exact Prod.ext e (Subtype.ext (hi.symm.trans ((congrArg (expand h) e).trans hj)))
      simp [eventCount, no]
    rw [← pow_mul, mul_comm k, pow_mul]
    exact (affineHash_pairwise e i.2.val j.2.val).le
  have count : Fintype.card I = Fintype.card (Transcript d) * eventCount _ S := by
    rw [eventCount_card, Nat.card_eq_fintype_card, Fintype.card_prod]
  rw [← count]
  refine (hit_bound E (2^k) one two).trans (Nat.mul_le_mul_left _ (eventCount_mono ?_))
  rintro h ⟨i, hi⟩
  exact ⟨i.1, (show expand h i.1 = i.2.val from hi).symm ▸ i.2.property⟩

/-- Common probability mass of the uniform challenge distribution
and the sampler's successful outputs, scaled by the two space sizes. -/
noncomputable def overlap (f : Transcript k → Bool) (out : Transcript k → Transcript d) :=
  ∑ r : Transcript d, min (2^k) (Fintype.card (Transcript d) *
    eventCount _ (fun z => f z = true ∧ out z = r))

/-- Restrict a long seed to an affine image of the challenge cube.
One fixed matrix and one fixed translation preserve half the overlap. -/
theorem restrict_seed (f : Transcript k → Bool) (out : Transcript k → Transcript d) :
    ∃ h : Matrix k d, overlap f out ≤ 2 * 2^k *
      eventCount _ (outputs (f ∘ expand h) (out ∘ expand h)) := by
  let R (r : Transcript d) (z : Transcript k) := f z = true ∧ out z = r
  let E (w : Transcript d × Matrix k d) := ∃ s, R w.1 (expand w.2 s)
  let count (h : Matrix k d) := eventCount _ (outputs (f ∘ expand h) (out ∘ expand h))
  obtain ⟨h, _, best⟩ := Finset.exists_max_image Finset.univ count Finset.univ_nonempty
  have first : Fintype.card (Matrix k d) * overlap f out ≤ 2 * 2^k * eventCount _ E := by
    rw [overlap, eventCount_pair, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => bucket d (R r)
  have second : eventCount _ E ≤ Fintype.card (Matrix k d) * count h := by
    rw [← eventCount_equiv (Equiv.prodComm _ _) E, eventCount_pair]
    exact (Finset.sum_le_sum fun s hs => best s hs).trans_eq (by simp)
  refine ⟨h, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := Matrix k d))⟩
  exact first.trans ((Nat.mul_le_mul_left _ second).trans_eq (mul_left_comm _ _ _))

theorem restrict_rate (f : Transcript k → Bool) (out : Transcript k → Transcript d) {p : Nat}
    (ok : Fintype.card (Transcript d) * 2^k ≤ p * overlap f out) :
    ∃ h : Matrix k d, Fintype.card (Transcript d) ≤ 2 * p *
      eventCount _ (outputs (f ∘ expand h) (out ∘ expand h)) := by
  obtain ⟨h, hh⟩ := restrict_seed f out
  refine ⟨h, Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^k)⟩
  exact ok.trans ((Nat.mul_le_mul_left _ hh).trans_eq (by ring))

end NPOracle.H2Lowness.ParityFilter.Probe.Sampler
