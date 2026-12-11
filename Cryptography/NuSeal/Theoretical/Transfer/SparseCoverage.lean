import Theoretical.Probability.IsolationMenu
import MathlibImports

/-!
Exact sparse-index coverage for the unrestricted primitive-index argument in
original theory §10.3 and phase-two specification §6.3. The index map is the
original integer `nextpow2 (C * (t + 1)^d)`, not a dense-good-index surrogate.
The arbitrary good-index set need not be decidable or have positive density.

This file proves arithmetic and infinitude. It does not infer cryptographic
hardness from NP-hardness, and does not replace the separate actual-role menu
coverage obligation of §10.4.
-/
namespace NuSeal

/-- Fixed polynomial bound for the NP-to-source reduction. -/
def reductionIndexBound (C d t : ℕ) : ℕ := C * (t + 1) ^ d

/-- The exact source padding target used at primitive index `t`. -/
def paddedSourceIndex (C d t : ℕ) : ℕ :=
  nextPowerOfTwo (reductionIndexBound C d t)

/-- An elementary integer bound for the increment of a fixed power. -/
theorem successor_power_increment_bound (n k : ℕ) (hn : 1 ≤ n) :
    (n + 1) ^ (k + 1) ≤ n ^ (k + 1) + 3 ^ k * n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : n ^ k ≤ n ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hthree : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hmul := Nat.mul_le_mul_right (n + 1) ih
    have hsmall := Nat.mul_le_mul_left (3 ^ k) hpow
    have hunit := Nat.mul_le_mul_right (n ^ (k + 1)) hthree
    rw [pow_succ (n + 1)]
    calc
      (n + 1) ^ (k + 1) * (n + 1) ≤
          (n ^ (k + 1) + 3 ^ k * n ^ k) * (n + 1) := hmul
      _ ≤ n ^ (k + 1 + 1) + 3 ^ (k + 1) * n ^ (k + 1) := by
        rw [pow_succ n (k + 1), pow_succ 3]
        have heq : n ^ k * n = n ^ (k + 1) := (pow_succ n k).symm
        nlinarith

/-- In particular, adjacent polynomial values eventually have ratio below two.
The statement is division-free and uses an explicit constant threshold. -/
theorem successor_power_lt_twice (n d : ℕ) (hn : 3 ^ d < n) :
    (n + 1) ^ d < 2 * n ^ d := by
  cases d with
  | zero => simp
  | succ k =>
    have hn1 : 1 ≤ n := by
      have : 0 < 3 ^ (k + 1) := by positivity
      omega
    have hbound := successor_power_increment_bound n k hn1
    have hcoef : 3 ^ k < n :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hn
    have hpos : 0 < n ^ k := Nat.pow_pos (by omega)
    have hstrict := Nat.mul_lt_mul_of_pos_right hcoef hpos
    have heq : n * n ^ k = n ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_comm _ _
    rw [heq] at hstrict
    omega

theorem reductionIndexBound_pos (C d t : ℕ) (hC : 1 ≤ C) :
    0 < reductionIndexBound C d t := by
  unfold reductionIndexBound
  positivity

/-- Positive degree is essential for an unbounded padding map. -/
theorem reductionIndexBound_strictMono (C d : ℕ) (hC : 1 ≤ C) (hd : 1 ≤ d) :
    StrictMono (reductionIndexBound C d) := by
  intro a b hab
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (by omega) (by omega)) (by omega)

theorem reductionIndexBound_monotone (C d : ℕ) (hC : 1 ≤ C) (hd : 1 ≤ d) :
    Monotone (reductionIndexBound C d) :=
  (reductionIndexBound_strictMono C d hC hd).monotone

theorem index_succ_le_reductionIndexBound (C d t : ℕ)
    (hC : 1 ≤ C) (hd : 1 ≤ d) : t + 1 ≤ reductionIndexBound C d t := by
  have hp := Nat.le_self_pow (by omega : d ≠ 0) (t + 1)
  have hm := Nat.mul_le_mul_right ((t + 1) ^ d) hC
  unfold reductionIndexBound
  omega

theorem reductionIndexBound_unbounded (C d B : ℕ) (hC : 1 ≤ C) (hd : 1 ≤ d) :
    ∃ t, B < reductionIndexBound C d t := by
  exact ⟨B, lt_of_lt_of_le (by omega) (index_succ_le_reductionIndexBound C d B hC hd)⟩

/-- Exact adjacent bound at the predecessor; no asymptotic real-number oracle. -/
theorem reductionIndexBound_lt_twice_previous (C d t : ℕ)
    (hC : 1 ≤ C) (ht : 3 ^ d < t) :
    reductionIndexBound C d t < 2 * reductionIndexBound C d (t - 1) := by
  have ht1 : 1 ≤ t := by
    have : 0 < 3 ^ d := by positivity
    omega
  have h := Nat.mul_lt_mul_of_pos_left (successor_power_lt_twice t d ht)
    (show 0 < C by omega)
  simpa [reductionIndexBound, Nat.sub_add_cancel ht1, mul_left_comm, mul_assoc] using h

/-- The open lower half and closed upper half determine the dyadic ceiling. -/
theorem nextPowerOfTwo_eq_pow_succ_of_bracket (a e : ℕ)
    (hlo : 2 ^ e < a) (hhi : a ≤ 2 ^ (e + 1)) :
    nextPowerOfTwo a = 2 ^ (e + 1) := by
  have hupper : nextPowerOfTwo a ≤ 2 ^ (e + 1) :=
    (nextPowerOfTwo_le_pow_iff a (e + 1)).mpr hhi
  have hlower : 2 ^ e < nextPowerOfTwo a := lt_of_lt_of_le hlo (le_nextPowerOfTwo a)
  have hu : Nat.clog 2 a ≤ e + 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hupper
  have hl : e < Nat.clog 2 a :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlower
  have he : Nat.clog 2 a = e + 1 := by omega
  simp [nextPowerOfTwo, he]

/-- Choose the least primitive index crossing the half-target. Its predecessor
is below that half, and the adjacent bound prevents skipping the target. -/
theorem dyadic_coverage_bracket (C d e : ℕ) (hC : 1 ≤ C) (hd : 1 ≤ d)
    (he : reductionIndexBound C d (3 ^ d) ≤ 2 ^ e) :
    ∃ t, 2 ^ e < reductionIndexBound C d t ∧
      reductionIndexBound C d t ≤ 2 ^ (e + 1) ∧
      paddedSourceIndex C d t = 2 ^ (e + 1) := by
  let hex : ∃ t, 2 ^ e < reductionIndexBound C d t :=
    reductionIndexBound_unbounded C d (2 ^ e) hC hd
  let t := Nat.find hex
  have hlo : 2 ^ e < reductionIndexBound C d t := Nat.find_spec hex
  have ht : 3 ^ d < t := by
    by_contra h
    have hp := reductionIndexBound_monotone C d hC hd (show t ≤ 3 ^ d by omega)
    omega
  have ht0 : 0 < t := by
    have : 0 < 3 ^ d := by positivity
    omega
  have hprev : reductionIndexBound C d (t - 1) ≤ 2 ^ e := by
    have hmin := Nat.find_min hex (show t - 1 < t by omega)
    omega
  have hstep := reductionIndexBound_lt_twice_previous C d t hC ht
  have hhi : reductionIndexBound C d t ≤ 2 ^ (e + 1) := by
    rw [pow_succ]
    omega
  exact ⟨t, hlo, hhi, nextPowerOfTwo_eq_pow_succ_of_bracket _ e hlo hhi⟩

/-- Every sufficiently large dyadic target is hit, with an explicit threshold. -/
theorem every_large_dyadic_is_paddedSourceIndex (C d M : ℕ)
    (hC : 1 ≤ C) (hd : 1 ≤ d) (hdyadic : ∃ e, M = 2 ^ e)
    (hM : 2 * reductionIndexBound C d (3 ^ d) ≤ M) :
    ∃ t, paddedSourceIndex C d t = M := by
  obtain ⟨e, rfl⟩ := hdyadic
  cases e with
  | zero =>
    have hp := reductionIndexBound_pos C d (3 ^ d) hC
    norm_num at hM
    omega
  | succ e =>
    have he : reductionIndexBound C d (3 ^ d) ≤ 2 ^ e := by
      rw [pow_succ] at hM
      omega
    obtain ⟨t, _, _, ht⟩ := dyadic_coverage_bracket C d e hC hd he
    exact ⟨t, ht⟩

/-- The full dense source remains polynomial in the primitive index: the exact
padding adds a factor strictly below two to the original polynomial bound. -/
theorem paddedSourceIndex_lt_twice_bound (C d t : ℕ) (hC : 1 ≤ C) :
    paddedSourceIndex C d t < 2 * C * (t + 1) ^ d := by
  have h := pow_clog_lt_twice (reductionIndexBound C d t)
    (reductionIndexBound_pos C d t hC)
  simpa [paddedSourceIndex, nextPowerOfTwo, reductionIndexBound, mul_assoc] using h

/-- Any fixed polynomial cost in the source index and primitive index remains
polynomial after padding. This covers dense source size and index-dependent
advice length once their individual polynomial bounds are supplied. -/
theorem polynomial_cost_after_padding (C d A k j t : ℕ) (hC : 1 ≤ C) :
    A * (paddedSourceIndex C d t + 1) ^ k * (t + 1) ^ j ≤
      A * (2 * C) ^ k * (t + 1) ^ (d * k + j) := by
  have hbound := paddedSourceIndex_lt_twice_bound C d t hC
  have hstep : paddedSourceIndex C d t + 1 ≤ 2 * C * (t + 1) ^ d := by omega
  have hpower := Nat.pow_le_pow_left hstep k
  have hcost := Nat.mul_le_mul_right ((t + 1) ^ j) (Nat.mul_le_mul_left A hpower)
  simpa only [mul_pow, ← pow_mul, pow_add, mul_assoc] using hcost

/-- Every output is an actual dyadic source target. -/
theorem paddedSourceIndex_is_dyadic (C d t : ℕ) :
    ∃ e, paddedSourceIndex C d t = 2 ^ e :=
  ⟨Nat.clog 2 (reductionIndexBound C d t), rfl⟩

theorem index_lt_paddedSourceIndex (C d t : ℕ) (hC : 1 ≤ C) (hd : 1 ≤ d) :
    t < paddedSourceIndex C d t := by
  have hp := index_succ_le_reductionIndexBound C d t hC hd
  have hf := le_nextPowerOfTwo (reductionIndexBound C d t)
  change t < nextPowerOfTwo (reductionIndexBound C d t)
  omega

/-- Each fiber is finite even though several adjacent primitive indices can
have the same padded source index. -/
theorem paddedSourceIndex_finite_fiber (C d M : ℕ) (hC : 1 ≤ C) (hd : 1 ≤ d) :
    {t | paddedSourceIndex C d t = M}.Finite := by
  apply (Set.finite_Iio M).subset
  intro t ht
  change paddedSourceIndex C d t = M at ht
  have h := index_lt_paddedSourceIndex C d t hC hd
  simpa only [Set.mem_Iio, ht] using h

/-- An arbitrary infinite good dyadic set pulls back to infinitely many
primitive indices. No density, decidability, or algorithm for finding the good
set is assumed or supplied. -/
theorem infinite_sparse_good_indices_pull_back (C d : ℕ) (G : Set ℕ)
    (hC : 1 ≤ C) (hd : 1 ≤ d) (hG : G.Infinite)
    (hdyadic : ∀ M ∈ G, ∃ e, M = 2 ^ e) :
    {t | paddedSourceIndex C d t ∈ G}.Infinite := by
  let T := 2 * reductionIndexBound C d (3 ^ d)
  have htail : (G \ Set.Iio T).Infinite := hG.sdiff (Set.finite_Iio T)
  intro hfinite
  have himage := hfinite.image (paddedSourceIndex C d)
  apply htail
  apply himage.subset
  intro M hM
  obtain ⟨t, ht⟩ := every_large_dyadic_is_paddedSourceIndex C d M hC hd
    (hdyadic M hM.1) (show T ≤ M by simpa using hM.2)
  exact ⟨t, by simpa [ht] using hM.1, ht⟩

/-- Removing every primitive index below an arbitrary cutoff preserves the
infinite pullback. This is the interface for eventual OT support separation. -/
theorem infinite_sparse_good_indices_above_cutoff (C d L : ℕ) (G : Set ℕ)
    (hC : 1 ≤ C) (hd : 1 ≤ d) (hG : G.Infinite)
    (hdyadic : ∀ M ∈ G, ∃ e, M = 2 ^ e) :
    {t | L ≤ t ∧ paddedSourceIndex C d t ∈ G}.Infinite := by
  have hinf := (infinite_sparse_good_indices_pull_back C d G hC hd hG hdyadic).sdiff
    (Set.finite_Iio L)
  apply hinf.mono
  intro t ht
  exact ⟨by simpa using ht.2, ht.1⟩

/-- Arithmetic form of the final contrapositive. A separate primitive-security
argument may supply the finite primitive-success premise; NP-hardness alone
cannot supply it. The security premise must cover unrestricted primitive
indices, as opposed to an arbitrary unproved sparse role collection. -/
theorem finite_pullback_implies_finite_good_source_indices (C d : ℕ) (G : Set ℕ)
    (hC : 1 ≤ C) (hd : 1 ≤ d)
    (hdyadic : ∀ M ∈ G, ∃ e, M = 2 ^ e)
    (hfinite : {t | paddedSourceIndex C d t ∈ G}.Finite) : G.Finite := by
  by_contra hG
  exact infinite_sparse_good_indices_pull_back C d G hC hd hG hdyadic hfinite

end NuSeal
