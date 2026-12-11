import Paper.FairSamplingModel
import Paper.CompleteNegative
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic

namespace NPOracle

namespace FairSampling

private theorem reject_iff {d reject blocks : Nat} (t : Tape d reject blocks) :
    first t = none ↔ ∀ i, ∃ j : Fin reject, t i = Sum.inr j := by
  induction blocks with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ blocks ih =>
    cases ht : t 0 with
    | inl a =>
      constructor
      · intro h
        simp [first, ht] at h
      · intro h
        obtain ⟨j, hj⟩ := h 0
        rw [ht] at hj
        cases hj
    | inr a =>
      simp only [first, ht, ih]
      constructor
      · intro h i
        exact Fin.cases ⟨a, ht⟩ (fun i => h i) i
      · exact fun h i => h i.succ

private noncomputable def failedTapes {d reject blocks : Nat} :
    {t : Tape d reject blocks // first t = none} ≃ (Fin blocks → Fin reject) where
  toFun t i := Classical.choose ((reject_iff t.val).mp t.property i)
  invFun s := ⟨fun i => Sum.inr (s i), (reject_iff _).mpr (fun i => ⟨s i, rfl⟩)⟩
  left_inv t := Subtype.ext (funext fun i =>
    (Classical.choose_spec ((reject_iff t.val).mp t.property i)).symm)
  right_inv s := funext fun i =>
    (Sum.inr.inj (Classical.choose_spec ((reject_iff _).mp ((reject_iff _).mpr (fun j => ⟨s j, rfl⟩)) i))).symm

theorem failed_tapes_card (d reject blocks : Nat) :
    Nat.card {t : Tape d reject blocks // first t = none} = reject ^ blocks := by
  rw [Nat.card_congr failedTapes, Nat.card_eq_fintype_card]
  simp

private theorem first_relabels {d reject blocks : Nat} (e : Equiv.Perm (Fin d))
    (t : Tape d reject blocks) :
    first (fun i => Equiv.sumCongr e (Equiv.refl (Fin reject)) (t i)) = (first t).map e := by
  induction blocks with
  | zero => rfl
  | succ blocks ih =>
    cases ht : t 0 <;> simp only [first, ht, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, Equiv.refl_apply, Option.map_some]
    exact ih (Fin.tail t)

theorem uniform_among_acceptances {d reject blocks : Nat} (a b : Fin d) :
    Nat.card {t : Tape d reject blocks // first t = some a} =
      Nat.card {t : Tape d reject blocks // first t = some b} := by
  let p : Equiv.Perm (Fin d) := Equiv.swap a b
  let e : Equiv.Perm (Fin d ⊕ Fin reject) := Equiv.sumCongr p (Equiv.refl _)
  let f : {t : Tape d reject blocks // first t = some a} ≃
      {t : Tape d reject blocks // first t = some b} :=
    { toFun := fun t => ⟨fun i => e (t.val i), by
        rw [show first (fun i => e (t.val i)) = (first t.val).map p from first_relabels p t.val,
          t.property]
        simp [p]⟩
      invFun := fun t => ⟨fun i => e (t.val i), by
        rw [show first (fun i => e (t.val i)) = (first t.val).map p from first_relabels p t.val,
          t.property]
        simp [p]⟩
      left_inv := fun t => Subtype.ext (funext fun i => by
        change e (e (t.val i)) = t.val i
        cases t.val i <;> simp [e, p])
      right_inv := fun t => Subtype.ext (funext fun i => by
        change e (e (t.val i)) = t.val i
        cases t.val i <;> simp [e, p]) }
  exact Nat.card_congr f

private theorem small_power_two (d : Nat) (hd : 0 < d) :
    ∃ bits, d ≤ 2 ^ bits ∧ 2 ^ bits ≤ 2 * d := by
  let P (k : Nat) := d ≤ 2 ^ k
  have ex : ∃ k, P k := ⟨d, Nat.le_of_lt (Nat.lt_two_pow_self)⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  generalize he : Nat.find ex = b
  cases b with
  | zero => simpa using (show 1 ≤ 2 * d by omega)
  | succ b =>
    have hnot : ¬ P b := fun hb => by
      have hle := Nat.find_min' ex hb
      omega
    dsimp [P] at hnot
    rw [Nat.pow_succ]
    omega

private def blockBits (k : Nat) : Transcript k ≃ Fin (2 ^ k) where
  toFun := fun x => ⟨binaryValue x, binary_bound x⟩
  invFun := fun i => binaryTranscript k i.val
  left_inv := encode_binaryValue
  right_inv := fun i => Fin.ext (by
    change binaryValue (binaryTranscript k i.val) = i.val
    rw [binaryValue_encode, Nat.mod_eq_of_lt i.isLt])

private def twoAlphabets (d reject bits : Nat) (h : d + reject = 2 ^ bits) :
    Transcript bits ≃ Fin d ⊕ Fin reject :=
  (blockBits bits).trans ((finCongr h.symm).trans finSumFinEquiv.symm)

theorem bounded_fair_blocks (d : Nat) (hd : 0 < d) :
    ∃ bits reject, Nonempty (Transcript bits ≃ Fin d ⊕ Fin reject) ∧
      d + reject = 2 ^ bits ∧ 2 * reject ≤ 2 ^ bits := by
  obtain ⟨bits, hl, hu⟩ := small_power_two d hd
  let reject := 2 ^ bits - d
  have h : d + reject = 2 ^ bits := by dsimp [reject]; omega
  refine ⟨bits, reject, ⟨twoAlphabets d reject bits h⟩, h, ?_⟩
  dsimp [reject]
  omega

theorem failure_probability_half (d reject blocks bits : Nat)
    (h : d + reject = 2 ^ bits) (hhalf : 2 * reject ≤ 2 ^ bits) :
    (Nat.card {t : Tape d reject blocks // first t = none} : ℝ) /
      (Nat.card (Tape d reject blocks) : ℝ) ≤ (1 / 2 : ℝ) ^ blocks := by
  rw [failed_tapes_card, Nat.card_eq_fintype_card]
  simp only [Tape, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, h, Nat.cast_pow, Nat.cast_ofNat,
    ← div_pow]
  have hp : 0 < (2 : ℝ) ^ bits := pow_pos (by norm_num) _
  apply pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hp.le)
  rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2), one_mul]
  exact_mod_cast (Nat.mul_comm reject 2 ▸ hhalf)

end FairSampling

end NPOracle
